#!/usr/bin/env python3
"""The bridge gate: `pr1-cert` on the fixtures in scripts/bridge/fixtures.

The OO certificates in the fixtures were written by open-ontologies v2.2.0
(base: `--profile owl-rl-ext`, the others: `--profile owl-rl`), so the
gate does not need OO. Six positive controls must be certified, and six
negative tests must be refused with the named check:

  N1 a mutated derivation step          -> OOCert.checkCert
  N2 a closure missing one rule instance -> noCheck, naming the missing triple
  N3 a wrong bijection                  -> structural
  N4 an O1 that violates repair (a)     -> hypothesis O1.AnonFree, in both
     variants (an anonymous individual and an undeclared named one)
  N5 a mutated refutation step          -> OOCert.checkRefutationFast
  N6 the no side for an O1 with an anonymous individual -> O1.AnonFree
     (the closure check has no guarded variant)

P6 is the guarded route: an O1 with an anonymous individual that declares
its named individuals is certified entailed by `entailed_guarded_tab`.

BRIDGE_SELFTEST_SABOTAGE=N1 (or N2 ... N6) skips that mutation, so the
negative test sees a valid input, is certified, and the gate fails: the way
to see that the gate can fail.

Usage: selftest.py  (exit 0 when every expectation holds)
"""
import json
import os
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
EXE = os.path.join(ROOT, ".lake", "build", "bin", "pr1-cert")
FIX = os.path.join(HERE, "fixtures")
SABOTAGE = os.environ.get("BRIDGE_SELFTEST_SABOTAGE", "")


def py(script, *args):
    p = subprocess.run([sys.executable, "-I", os.path.join(HERE, script), *args],
                       capture_output=True, text=True)
    if p.returncode != 0:
        raise SystemExit(f"{script} failed: {p.stderr}")


def prepare(work, name, o2name=None):
    """Front end, table and bijection for a fixture; returns the paths."""
    d = tempfile.mkdtemp(prefix=name + ("-" + o2name if o2name else "") + "-", dir=work)
    shutil.copytree(os.path.join(FIX, name, "cert"), os.path.join(d, "cert"))
    o1 = os.path.join(d, "o1.json")
    py("fs2json.py", os.path.join(FIX, name, "premise.ofn"), o1)
    args = [EXE, "graph", o1]
    o2 = None
    if o2name:
        o2 = os.path.join(d, "o2.json")
        py("fs2json.py", os.path.join(FIX, name, o2name + ".ofn"), o2)
        args.append(o2)
    g = subprocess.run(args, capture_output=True, text=True, check=True)
    gpath = os.path.join(d, "graph.json")
    open(gpath, "w").write(g.stdout)
    tab = os.path.join(d, "tab.json")
    py("littable.py", gpath, tab)
    bij = os.path.join(d, "bij.tsv")
    py("bij.py", os.path.join(d, "cert", "asserted.tsv"), gpath, bij)
    return {"dir": d, "o1": o1, "o2": o2, "cert": os.path.join(d, "cert"), "tab": tab, "bij": bij}


def check(p, *extra):
    cmd = [EXE, "check", "--o1", p["o1"]] + (["--o2", p["o2"]] if p["o2"] else []) + \
        ["--cert", p["cert"], "--bij", p["bij"], "--table", p["tab"], *extra]
    c = subprocess.run(cmd, capture_output=True, text=True)
    return json.loads(c.stdout)


def mutate_line(path, pick, change):
    lines = open(path, encoding="utf-8").read().splitlines()
    i = next(i for i, l in enumerate(lines) if pick(l))
    lines[i] = change(lines[i])
    open(path, "w", encoding="utf-8").write("\n".join(lines) + "\n")
    return lines[i]


def main():
    work = tempfile.mkdtemp(prefix="pr1-selftest-")
    results, ok = [], True

    def expect(name, out, verdict, check_has=None, detail_has=None):
        nonlocal ok
        good = out["verdict"] == verdict
        if check_has is not None:
            good = good and check_has in out.get("failed_check", "")
        if detail_has is not None:
            good = good and detail_has in out.get("detail", "")
        ok = ok and good
        results.append((name, "PASS" if good else "FAIL", out["verdict"],
                        out.get("failed_check", out.get("theorem", "")),
                        out.get("detail", "")[:110]))

    try:
        ent = prepare(work, "base", "entailed")
        expect("P1 entailed", check(ent), "certified-entailed")

        nent = prepare(work, "base", "not-entailed")
        closure = os.path.join(nent["dir"], "closure.tsv")
        expect("P2 not entailed, completed closure",
               check(nent, "--complete", "--dump-closure", closure), "certified-not-entailed")
        expect("P3 not entailed, supplied closure", check(nent, "--closure", closure),
               "certified-not-entailed")

        cons = prepare(work, "base")
        expect("P4 consistent", check(cons, "--complete"), "certified-consistent")

        clash = prepare(work, "clash")
        expect("P5 inconsistent", check(clash), "certified-inconsistent")

        guarded = prepare(work, "anon-decl", "entailed")
        out = check(guarded)
        expect("P6 entailed, guarded route", out, "certified-entailed")
        if out.get("theorem") != "OwlRlPr1.Bridge.entailed_guarded_tab":
            ok = False
            results.append(("P6 theorem", "FAIL", out.get("theorem", ""), "", ""))

        # N1: a derivation step whose conclusion is changed
        n1 = prepare(work, "base", "entailed")
        if SABOTAGE != "N1":
            mutate_line(os.path.join(n1["cert"], "derivations.tsv"),
                        lambda l: l.startswith("rdfs9") and "example.org/C>" in l.split("\t")[3],
                        lambda l: "\t".join(l.split("\t")[:3] + ["<http://example.org/D>"] + l.split("\t")[4:]))
        expect("N1 mutated derivation step", check(n1), "refused", check_has="OOCert.checkCert")

        # N2: the supplied closure without one triple that a rule instance needs
        n2 = dict(nent)
        cut = os.path.join(nent["dir"], "closure-cut.tsv")
        lines = open(closure, encoding="utf-8").read().splitlines()
        target = "<http://example.org/a>\t<http://www.w3.org/1999/02/22-rdf-syntax-ns#type>\t<http://example.org/C>"
        assert target in lines, "the completed closure has a rdf:type C"
        if SABOTAGE != "N2":
            lines = [l for l in lines if l != target]
        open(cut, "w", encoding="utf-8").write("\n".join(lines) + "\n")
        expect("N2 closure missing one rule instance", check(n2, "--closure", cut), "refused",
               check_has="noCheck",
               detail_has="missing <http://example.org/a> <http://www.w3.org/1999/02/22-rdf-syntax-ns#type> <http://example.org/C>")

        # N3: two blank nodes of the bijection swapped
        n3 = prepare(work, "base", "entailed")
        b = open(n3["bij"], encoding="utf-8").read().splitlines()
        assert len(b) >= 2, "the base fixture has at least two blank nodes"
        if SABOTAGE != "N3":
            l0, l1 = b[0].split("\t"), b[1].split("\t")
            b[0], b[1] = f"{l0[0]}\t{l1[1]}", f"{l1[0]}\t{l0[1]}"
        open(n3["bij"], "w", encoding="utf-8").write("\n".join(b) + "\n")
        expect("N3 wrong bijection", check(n3), "refused", check_has="structural")

        # N4: O1 with an anonymous individual, which repair (a) excludes
        n4 = prepare(work, "anon", "entailed")
        if SABOTAGE == "N4":
            n4 = prepare(work, "base", "entailed")
        expect("N4 O1 violating repair (a)", check(n4), "refused", check_has="O1.AnonFree")

        # N5: the refutation's final step with a premise changed
        n5 = prepare(work, "clash")
        if SABOTAGE != "N5":
            mutate_line(os.path.join(n5["cert"], "refutation.tsv"), lambda l: l.startswith("refute"),
                        lambda l: l.replace("<http://example.org/D>", "<http://example.org/E>"))
        expect("N5 mutated refutation step", check(n5), "refused",
               check_has="OOCert.checkRefutationFast")

        # N6: the no side, O1 with an anonymous individual
        n6 = prepare(work, "anon-decl", "not-entailed")
        if SABOTAGE == "N6":
            n6 = prepare(work, "base", "not-entailed")
        expect("N6 no side with an anonymous individual", check(n6, "--complete"), "refused",
               check_has="O1.AnonFree")
    finally:
        shutil.rmtree(work, ignore_errors=True)
    for r in results:
        print(" | ".join(r))
    print("bridge self-test:", "all expectations hold" if ok else "FAILED")
    sys.exit(0 if ok else 1)


if __name__ == "__main__":
    main()
