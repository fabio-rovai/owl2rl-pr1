#!/usr/bin/env python3
"""The attestation gate. Given a (hand-completed) Lean translation of one
pinned document, verify mechanically that

  (a) every pinned unit has exactly one field, in the structure of its table;
  (b) no field exists without a pinned unit (every structure in the file is a
      pinned table and every field in it is a pin);
  (c) every field's docstring, and every table structure's docstring, matches
      the pinned text byte for byte (after stripping Lean indentation), and the
      sha256 line matches the pinned hash;
  (d) the spec HTML still hashes to the value in specs/MANIFEST.json, and
      re-extracting it reproduces cells/<doc>.json exactly.

    python3 check.py --doc rbs [FILE.lean]
    python3 check.py --doc rbs --lean [--project DIR]   # read fields from Lean's environment
    python3 check.py --doc rbs FILE.lean --strict       # also fail on Untranslated fields

Exit status 0 when every check passes, 1 otherwise. The report names every
mismatch; nothing is summarised away.
"""

import argparse
import json
import os
import subprocess
import sys

import extract
import pinlib


class Report:
    def __init__(self):
        self.fails = []
        self.notes = []

    def fail(self, code, msg):
        self.fails.append("FAIL (%s) %s" % (code, msg))

    def note(self, msg):
        self.notes.append(msg)


def check_specs(doc, dc, specs_dir, cells_dir, manifest_path, rep):
    """(d): HTML hash against the manifest, cells file against re-extraction."""
    try:
        with open(manifest_path, encoding="utf-8") as f:
            manifest = json.load(f)
    except (OSError, ValueError) as e:
        rep.fail("d", "cannot read manifest %s: %s" % (manifest_path, e))
        return None
    entry = manifest.get(doc)
    if entry is None:
        rep.fail("d", "manifest has no entry for %s" % doc)
        return None
    path = os.path.join(specs_dir, os.path.basename(dc["file"]))
    try:
        with open(path, "rb") as f:
            raw = f.read()
    except OSError as e:
        rep.fail("d", "cannot read %s: %s" % (path, e))
        return None
    got = pinlib.sha256_bytes(raw)
    if got != entry["sha256"]:
        rep.fail("d", "%s sha256 %s does not match manifest %s (%d bytes, manifest %d)" % (
            dc["file"], got, entry["sha256"], len(raw), entry["bytes"]))
    cells_path = os.path.join(cells_dir, doc + ".json")
    try:
        with open(cells_path, encoding="utf-8") as f:
            cells_text = f.read()
        cells = json.loads(cells_text)
    except (OSError, ValueError) as e:
        rep.fail("d", "cannot read %s: %s" % (cells_path, e))
        return None
    if cells.get("html_sha256") != entry["sha256"]:
        rep.fail("d", "%s records html_sha256 %s, manifest has %s" % (
            cells_path, cells.get("html_sha256"), entry["sha256"]))
    fresh = extract.dumps(extract.extract(doc, dc, specs_dir))
    if fresh != cells_text:
        a, b = fresh.split("\n"), cells_text.split("\n")
        k = next((i for i in range(min(len(a), len(b))) if a[i] != b[i]), min(len(a), len(b)))
        rep.fail("d", "%s differs from a fresh extraction of %s, first at line %d:\n"
                 "      extracted: %s\n      cells file: %s" % (
                     cells_path, dc["file"], k + 1,
                     a[k][:160] if k < len(a) else "<end>", b[k][:160] if k < len(b) else "<end>"))
    return cells


def lean_structures_text(path):
    with open(path, encoding="utf-8") as f:
        src = f.read()
    out = []
    for s in pinlib.read_lean_structures(src):
        out.append({
            "name": s["name"], "doc": s["doc"], "parents": [],
            "where": "%s:%d" % (path, s["line"]),
            "fields": [{"name": f["name"], "doc": f["doc"], "declared": True,
                        "untranslated": 'Untranslated "' in f["statement"],
                        "where": "%s:%d" % (path, f["line"])} for f in s["fields"]],
        })
    return out


def lean_structures_env(module, project):
    env = dict(os.environ)
    env["PATH"] = os.path.expanduser("~/.elan/bin") + os.pathsep + env.get("PATH", "")
    b = subprocess.run(["lake", "build", module], cwd=project, env=env,
                       capture_output=True, text=True)
    if b.returncode != 0:
        raise RuntimeError("lake build %s failed:\n%s%s" % (module, b.stdout[-2000:], b.stderr[-2000:]))
    r = subprocess.run(["lake", "env", "lean", "--run",
                        os.path.join(pinlib.ROOT, "tools", "DumpPins.lean"), module],
                       cwd=project, env=env, capture_output=True, text=True)
    if r.returncode != 0:
        raise RuntimeError("DumpPins failed:\n%s%s" % (r.stdout[-2000:], r.stderr[-2000:]))
    data = json.loads(r.stdout)
    for s in data:
        s["where"] = s["name"]
        for f in s["fields"]:
            f["where"] = s["name"] + "." + f["name"]
    return sorted(data, key=lambda s: s["name"])


def short(name):
    return name.split(".")[-1]


def first_diff(exp, got):
    for i in range(max(len(exp), len(got))):
        e = exp[i] if i < len(exp) else "<no line>"
        g = got[i] if i < len(got) else "<no line>"
        if e != g:
            return i + 1, e, g
    return None


def check_fields(doc, cells, structs, rep):
    tables = [t for t in cells["tables"] if t["in_scope"]]
    by_struct = {t["struct"]: t for t in tables}
    pins = {}
    for t in tables:
        for u in t["units"]:
            pins[u["id"]] = (t, u)
    found = {}
    nfields = 0
    untranslated = 0
    for s in structs:
        sname = short(s["name"])
        t = by_struct.get(sname)
        if s.get("parents"):
            rep.fail("b", "structure %s extends %s; pinned structures must declare their fields directly"
                     % (s["where"], ", ".join(s["parents"])))
        if t is None:
            for f in s["fields"]:
                nfields += 1
                rep.fail("b", "field %s.%s (%s) is in structure %s, which is not a pinned table" % (
                    sname, f["name"], f["where"], sname))
            if not s["fields"]:
                rep.fail("b", "structure %s (%s) is not a pinned table" % (sname, s["where"]))
            continue
        exp_sdoc = pinlib.table_docstring_lines(cells, t)
        got_sdoc = pinlib.canonical_doc(s["doc"]) if s["doc"] is not None else []
        d = first_diff(exp_sdoc, got_sdoc)
        if d:
            rep.fail("c", "structure %s docstring differs from the pinned table header at line %d:\n"
                     "      pinned: %s\n      file:   %s" % (sname, d[0], d[1], d[2]))
        for f in s["fields"]:
            nfields += 1
            if f.get("untranslated"):
                untranslated += 1
            if f["name"] not in pins:
                rep.fail("b", "field %s.%s (%s) has no pinned cell" % (sname, f["name"], f["where"]))
                continue
            found.setdefault(f["name"], []).append((sname, f))
    for pid, (t, u) in pins.items():
        hits = found.get(pid, [])
        if not hits:
            rep.fail("a", "pin %s %s (%s row %d) has no field" % (doc, pid, t["caption"], u["row"]))
            continue
        if len(hits) > 1:
            rep.fail("a", "pin %s %s has %d fields: %s" % (doc, pid, len(hits),
                                                         ", ".join(f["where"] for _, f in hits)))
        for sname, f in hits:
            if sname != t["struct"]:
                rep.fail("a", "pin %s %s is a field of %s; it belongs to %s" % (
                    doc, pid, sname, t["struct"]))
            exp = pinlib.pin_docstring_lines(u)
            if f["doc"] is None:
                rep.fail("c", "field %s.%s (%s) has no docstring; pinned text is %d lines" % (
                    sname, pid, f["where"], len(exp)))
                continue
            got = pinlib.canonical_doc(f["doc"])
            d = first_diff(exp, got)
            if d:
                body, hashline = got[:-1], got[-1] if got else ""
                selfhash = "sha256: " + pinlib.sha256_text("\n".join(body))
                why = ("its sha256 line no longer matches its own body"
                       if hashline != selfhash else "its body and sha256 line were both changed")
                rep.fail("c", "field %s.%s (%s) docstring differs from pinned cell at line %d (%s):\n"
                         "      pinned: %s\n      file:   %s" % (sname, pid, f["where"], d[0], why,
                                                               d[1], d[2]))
    return {"pins": len(pins), "fields": nfields, "untranslated": untranslated,
            "matched": sum(1 for p in pins if len(found.get(p, [])) == 1)}


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--doc", required=True)
    ap.add_argument("file", nargs="?", help="Lean file (text-level reader)")
    ap.add_argument("--lean", action="store_true",
                    help="read structures from Lean's elaborated environment (lake build + DumpPins)")
    ap.add_argument("--module", help="module for --lean (default W3CPinned.<Module>)")
    ap.add_argument("--project", default=pinlib.ROOT, help="lake project for --lean")
    ap.add_argument("--specs-dir", default=os.path.join(pinlib.ROOT, "specs"))
    ap.add_argument("--cells-dir", default=os.path.join(pinlib.ROOT, "cells"))
    ap.add_argument("--manifest", default=None)
    ap.add_argument("--strict", action="store_true", help="fail if any field is still Untranslated")
    args = ap.parse_args(argv)
    cfg = pinlib.load_config()
    if args.doc not in cfg["docs"]:
        print("unknown doc %s; one of %s" % (args.doc, ", ".join(cfg["docs"])), file=sys.stderr)
        return 2
    dc = cfg["docs"][args.doc]
    manifest = args.manifest or os.path.join(args.specs_dir, "MANIFEST.json")
    rep = Report()
    cells = check_specs(args.doc, dc, args.specs_dir, args.cells_dir, manifest, rep)
    stats = None
    source = None
    if cells is not None:
        try:
            if args.lean:
                module = args.module or "W3CPinned." + dc["module"]
                structs = lean_structures_env(module, args.project)
                source = "Lean environment of " + module
            else:
                path = args.file or os.path.join(pinlib.ROOT, "W3CPinned", dc["module"] + ".lean")
                structs = lean_structures_text(path)
                source = path
        except (OSError, RuntimeError, ValueError) as e:
            rep.fail("input", str(e))
            structs = None
        if structs is not None:
            stats = check_fields(args.doc, cells, structs, rep)
            if args.strict and stats["untranslated"]:
                rep.fail("strict", "%d fields are still Untranslated" % stats["untranslated"])
    print("check %s against %s" % (args.doc, source or "(no input read)"))
    if stats:
        print("  pins %(pins)d, fields %(fields)d, matched %(matched)d, untranslated %(untranslated)d" % stats)
    for line in rep.fails:
        print(line)
    print("RESULT: %s (%d failure%s)" % ("PASS" if not rep.fails else "FAIL", len(rep.fails),
                                         "" if len(rep.fails) == 1 else "s"))
    return 0 if not rep.fails else 1


if __name__ == "__main__":
    sys.exit(main())
