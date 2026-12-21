#!/usr/bin/env python3
"""Run open-ontologies v2.2.0 and `pr1-cert` over the W3C OWL 2 RL tests
that have both a functional-style and an RDF/XML premise, and over OO's own
functional-style fixture, and write the numbers to evidence/bridge/.

For every test, OO reasons twice: once over the W3C RDF/XML premise and once
over the functional-style premise read by OO's own OFN reader. Each run is
checked by `pr1-cert check --complete` once per semantic type of the test:
ConsistencyTest and InconsistencyTest without O2, PositiveEntailmentTest
with the conclusion, NegativeEntailmentTest with the nonconclusion.

Usage: run_corpus.py [--oo BIN] [--tests DIR] [--fixture FILE] [--out DIR]
"""
import argparse
import collections
import json
import os
import shutil
import subprocess
import sys
import tempfile
import time

sys.dont_write_bytecode = True

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(os.path.dirname(HERE))
EXE = os.path.join(ROOT, ".lake", "build", "bin", "pr1-cert")
EXPECT = {
    "ConsistencyTest": "certified-consistent",
    "InconsistencyTest": "certified-inconsistent",
    "PositiveEntailmentTest": "certified-entailed",
    "NegativeEntailmentTest": "certified-not-entailed",
}


def py(script, *args):
    return subprocess.run([sys.executable, "-I", os.path.join(HERE, script), *args],
                          capture_output=True, text=True)


PROFILE = "owl-rl"


def run_oo(oo, premise, work):
    dd, cert = os.path.join(work, "dd"), os.path.join(work, "cert")
    cmds = os.path.join(work, "cmds.txt")
    with open(cmds, "w") as f:
        f.write(f"load {premise}\nreason --profile {PROFILE} --certificate {cert}\n")
    t = time.monotonic()
    p = subprocess.run([oo, "--data-dir", dd, "batch", cmds], capture_output=True, text=True)
    ms = round((time.monotonic() - t) * 1000, 1)
    lines = [json.loads(l) for l in p.stdout.splitlines() if l.startswith("{")]
    # OO exits 1 when the graph has a clash, and still writes the certificate
    # and the refutation.
    res = {"oo_ms": ms, "oo_exit": p.returncode,
           "ok": all(os.path.exists(os.path.join(cert, n)) for n in ("asserted.tsv", "derivations.tsv"))}
    for l in lines:
        if l.get("command") == "load":
            res["triples_loaded"] = l.get("result", {}).get("triples_loaded")
            if not l.get("result", {}).get("ok", False):
                res["ok"] = False
                res["load_error"] = json.dumps(l.get("result"))[:300]
        if l.get("command") == "reason":
            r = l.get("result", {})
            res["inferred"] = r.get("inferred_count")
            res["by_rule"] = r.get("certificate", {}).get("by_rule")
    res["refutation"] = os.path.exists(os.path.join(cert, "refutation.tsv"))
    if not res["ok"]:
        res["stderr"] = p.stderr[-400:]
    return res, cert


def oo_answer(kind, cert, graph, o2_lines):
    """OO's own yes/no, read off its certificate: for an entailment test,
    whether every ground triple of RDF(O2) is asserted or derived; for a
    consistency test, whether it wrote a refutation."""
    if kind in ("ConsistencyTest", "InconsistencyTest"):
        return "inconsistent" if os.path.exists(os.path.join(cert, "refutation.tsv")) else "consistent"
    sys.path.insert(0, HERE)
    import bij  # noqa: E402
    have = set()
    for name in ("asserted.tsv",):
        for line in open(os.path.join(cert, name), encoding="utf-8"):
            if line.strip():
                have.add(tuple(bij.canon(x) for x in line.rstrip("\n").split("\t")))
    for line in open(os.path.join(cert, "derivations.tsv"), encoding="utf-8"):
        cols = line.rstrip("\n").split("\t")
        if len(cols) >= 4:
            have.add(tuple(bij.canon(x) for x in cols[1:4]))
    want = [tuple(bij.canon(x) for x in bij.split_nt(l)) for l in o2_lines]
    ground = [t for t in want if all(x[0] != "b" for x in t)]
    return "entailed" if all(t in have for t in ground) else "not-entailed"


def check_run(run, o1, o2, cert, work, label, oo_res):
    """Front end, table, bijection and `pr1-cert check --complete` for one
    question; fills `run` and returns it."""
    gpath, tpath, bpath = (os.path.join(work, n) for n in ("graph.json", "tab.json", "bij.tsv"))
    g = subprocess.run([EXE, "graph", o1] + ([o2] if o2 else []), capture_output=True, text=True)
    if g.returncode != 0:
        run.update(verdict="refused", failed_check="front end: pr1-cert graph",
                   detail=(g.stdout + g.stderr)[-300:])
        return run
    open(gpath, "w").write(g.stdout)
    graph = json.loads(g.stdout)
    py("littable.py", gpath, tpath)
    if not oo_res["ok"]:
        run.update(verdict="refused", failed_check="engine: OO did not produce a certificate",
                   detail=oo_res.get("load_error") or oo_res.get("stderr", ""))
        return run
    run["oo_answer"] = oo_answer(run["kind"], cert, graph, graph["rdf2"])
    b = py("bij.py", os.path.join(cert, "asserted.tsv"), gpath, bpath)
    if b.returncode != 0:
        open(bpath, "w").close()
        run["bijection_search"] = b.stderr.strip()[-300:]
    cmd = [EXE, "check", "--o1", o1] + (["--o2", o2] if o2 else []) + \
        ["--cert", cert, "--bij", bpath, "--table", tpath, "--complete", "--test", label]
    t = time.monotonic()
    c = subprocess.run(cmd, capture_output=True, text=True)
    run["check_wall_ms"] = round((time.monotonic() - t) * 1000, 1)
    try:
        out = json.loads(c.stdout)
    except json.JSONDecodeError:
        out = {"verdict": "refused", "failed_check": "pr1-cert crashed",
               "detail": (c.stdout + c.stderr)[-300:]}
    for key in ("datatype_map", "literal_table", "trusted_step", "test"):
        out.pop(key, None)
    run.update(out)
    return run


def one(test, kinds, premise_fs, premise_load, o2_fs, oo, work, source):
    rec = {"test": test, "source": source, "runs": []}
    o1 = os.path.join(work, "o1.json")
    p = py("fs2json.py", premise_fs, o1)
    if p.returncode != 0:
        rec["front_end_error"] = p.stderr[-300:]
        for k in kinds:
            rec["runs"].append({"kind": k, "expected": EXPECT[k], "verdict": "refused",
                                "failed_check": "front end: fs2json.py", "detail": p.stderr[-300:]})
        return rec, None, None
    oo_res, cert = run_oo(oo, premise_load, work)
    rec["oo"] = oo_res
    for k in kinds:
        run = {"kind": k, "expected": EXPECT[k]}
        o2 = None
        if k in ("PositiveEntailmentTest", "NegativeEntailmentTest"):
            o2 = os.path.join(work, "o2.json")
            p = py("fs2json.py", o2_fs, o2)
            if p.returncode != 0:
                run.update(verdict="refused", failed_check="front end: fs2json.py (O2)")
                rec["runs"].append(run)
                continue
        rec["runs"].append(check_run(run, o1, o2, cert, work, f"{test}:{source}:{k}", oo_res))
    return rec, o1, cert


RDF_TYPE = "http://www.w3.org/1999/02/22-rdf-syntax-ns#type"
SAME_AS = "http://www.w3.org/2002/07/owl#sameAs"
RESERVED = ("http://www.w3.org/1999/02/22-rdf-syntax-ns#", "http://www.w3.org/2000/01/rdf-schema#",
            "http://www.w3.org/2001/XMLSchema#", "http://www.w3.org/2002/07/owl#")


def signature(o1):
    """Declared classes and properties, and the named individuals, of O1."""
    doc = json.load(open(o1))
    decl = collections.defaultdict(set)
    inds = set()

    def walk(n):
        if isinstance(n, dict):
            if n.get("f") in ("ClassAssertion",):
                x = n["x"][1]
                if "i" in x:
                    inds.add(x["i"])
            if n.get("f") in ("ObjectPropertyAssertion", "NegativeObjectPropertyAssertion"):
                for x in n["x"][1:]:
                    if "i" in x:
                        inds.add(x["i"])
            if n.get("f") in ("DataPropertyAssertion", "NegativeDataPropertyAssertion"):
                if "i" in n["x"][1]:
                    inds.add(n["x"][1]["i"])
            if n.get("f") in ("SameIndividual", "DifferentIndividuals", "ObjectOneOf"):
                for x in n["x"]:
                    if "i" in x:
                        inds.add(x["i"])
            if n.get("f") == "ObjectHasValue" and "i" in n["x"][1]:
                inds.add(n["x"][1]["i"])
            for v in n.values():
                walk(v)
        elif isinstance(n, list):
            for v in n:
                walk(v)
    for a in doc["axioms"]:
        ax = a["ax"]
        if ax.get("f") == "Declaration":
            e = ax["x"][0]
            decl[e["f"]].add(e["x"][0]["i"])
        walk(ax)
    inds |= decl["NamedIndividual"]
    return decl, sorted(inds)


def fs_iri(i):
    return f"<{i}>"


def derived_queries(o1, cert, cap):
    """PR1-form questions about O1: the PR1 assertions among OO's derived
    triples (OO says yes), and class and object property assertions over the
    signature of O1 that OO neither asserts nor derives (OO says no)."""
    sys.path.insert(0, HERE)
    import bij  # noqa: E402
    decl, inds = signature(o1)
    cls = sorted(c for c in decl["Class"] if not c.startswith(RESERVED))
    ops = sorted(p for p in decl["ObjectProperty"] if not p.startswith(RESERVED))
    have = set()
    derived = []
    for line in open(os.path.join(cert, "asserted.tsv"), encoding="utf-8"):
        if line.strip():
            have.add(tuple(line.rstrip("\n").split("\t")))
    for line in open(os.path.join(cert, "derivations.tsv"), encoding="utf-8"):
        cols = line.rstrip("\n").split("\t")
        if len(cols) >= 4:
            t = tuple(cols[1:4])
            have.add(t)
            derived.append(t)
    def un(t):
        return t[1:-1] if t.startswith("<") else None
    pos = []
    for s, p, o in sorted(set(derived)):
        s_, p_, o_ = un(s), un(p), un(o)
        if s_ in inds and p_ == RDF_TYPE and o_ in cls:
            pos.append(("ClassAssertion", f"Declaration(Class({fs_iri(o_)})) ClassAssertion({fs_iri(o_)} {fs_iri(s_)})"))
        elif s_ in inds and p_ in ops and o_ in inds:
            pos.append(("ObjectPropertyAssertion", f"Declaration(ObjectProperty({fs_iri(p_)})) ObjectPropertyAssertion({fs_iri(p_)} {fs_iri(s_)} {fs_iri(o_)})"))
        elif s_ in inds and p_ == SAME_AS and o_ in inds and s_ != o_:
            pos.append(("SameIndividual", f"SameIndividual({fs_iri(s_)} {fs_iri(o_)})"))
    neg = []
    for c in cls:
        for a in inds:
            if (f"<{a}>", f"<{RDF_TYPE}>", f"<{c}>") not in have:
                neg.append(("ClassAssertion", f"Declaration(Class({fs_iri(c)})) ClassAssertion({fs_iri(c)} {fs_iri(a)})"))
    for p_ in ops:
        for a in inds:
            for b in inds:
                if (f"<{a}>", f"<{p_}>", f"<{b}>") not in have:
                    neg.append(("ObjectPropertyAssertion", f"Declaration(ObjectProperty({fs_iri(p_)})) ObjectPropertyAssertion({fs_iri(p_)} {fs_iri(a)} {fs_iri(b)})"))
    for a in inds:
        for b in inds:
            if a < b and (f"<{a}>", f"<{SAME_AS}>", f"<{b}>") not in have:
                neg.append(("SameIndividual", f"SameIndividual({fs_iri(a)} {fs_iri(b)})"))
    return pos[:cap], neg[:cap]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--oo", default=os.environ.get("OO_BIN") or shutil.which("open-ontologies") or "open-ontologies",
                    help="open-ontologies v2.2.0 binary (default: $OO_BIN, then PATH)")
    ap.add_argument("--tests", default=os.path.join(ROOT, "w3c", "owl2-tests", "rl"),
                    help="the RL test extraction (w3c/owl2-tests/PROVENANCE.json)")
    ap.add_argument("--fixture", default=os.path.join(HERE, "oo-fixture", "all_constructs.ofn"),
                    help="OO v2.2.0 tests/fixtures/ofn/all_constructs.ofn")
    ap.add_argument("--repros", default=os.path.join(HERE, "repros"),
                    help="smallest repros of OO incompleteness: premise.ofn, kind.txt, conclusion.ofn")
    ap.add_argument("--profile", default="owl-rl", help="OO's rule table: owl-rl or owl-rl-ext")
    ap.add_argument("--cap", type=int, default=12, help="derived questions per side per test")
    ap.add_argument("--out", default=os.path.join(ROOT, "evidence", "bridge"))
    a = ap.parse_args()
    global PROFILE
    PROFILE = a.profile
    index = json.load(open(os.path.join(a.tests, "index.json")))
    records, queries, repros = [], [], []
    base = tempfile.mkdtemp(prefix="pr1-corpus-")
    try:
        for t in index:
            f = t["files"]
            if "premise_fs" not in f or "premise_rdfxml" not in f:
                continue
            kinds = [k for k in t["semantic_types"] if k in EXPECT]
            o2 = f.get("conclusion_fs") or f.get("nonconclusion_fs")
            o2 = os.path.join(a.tests, o2) if o2 else None
            for source, prem in (("w3c-rdfxml", f["premise_rdfxml"]), ("oo-ofn-reader", f["premise_fs"])):
                work = os.path.join(base, t["id"], source)
                os.makedirs(work)
                rec, o1, cert = one(t["id"], kinds, os.path.join(a.tests, f["premise_fs"]),
                                    os.path.join(a.tests, prem), o2, a.oo, work, source)
                records.append(rec)
                if source != "w3c-rdfxml" or "ConsistencyTest" not in kinds or not rec.get("oo", {}).get("ok"):
                    continue
                pos, neg = derived_queries(o1, cert, a.cap)
                for side, qs in (("oo-derived", pos), ("oo-not-derived", neg)):
                    for n, (form, body) in enumerate(qs):
                        qdir = os.path.join(work, f"q-{side}-{n}")
                        os.makedirs(qdir)
                        fs = os.path.join(qdir, "o2.ofn")
                        open(fs, "w").write(f"Ontology(\n{body}\n)\n")
                        o2j = os.path.join(qdir, "o2.json")
                        run = {"kind": "PR1Query", "query": body, "form": form, "side": side,
                               "expected": None}
                        if py("fs2json.py", fs, o2j).returncode != 0:
                            run.update(verdict="refused", failed_check="front end: fs2json.py (O2)")
                        else:
                            check_run(run, o1, o2j, cert, qdir, f"{t['id']}:query:{side}:{n}", rec["oo"])
                        queries.append(dict(run, test=t["id"]))
        for name in sorted(os.listdir(a.repros)) if os.path.isdir(a.repros) else []:
            d = os.path.join(a.repros, name)
            kind = open(os.path.join(d, "kind.txt")).read().strip()
            concl = os.path.join(d, "conclusion.ofn")
            work = os.path.join(base, "repro", name)
            os.makedirs(work)
            rec = one(f"repro:{name}", [kind], os.path.join(d, "premise.ofn"),
                      os.path.join(d, "premise.ofn"), concl if os.path.exists(concl) else None,
                      a.oo, work, "oo-ofn-reader")[0]
            repros.append(rec)
        if os.path.exists(a.fixture):
            work = os.path.join(base, "oo-fixture", "oo-ofn-reader")
            os.makedirs(work)
            rec = one("oo:all_constructs.ofn", ["ConsistencyTest"], a.fixture, a.fixture,
                      None, a.oo, work, "oo-ofn-reader")[0]
            for r in rec["runs"]:
                r["expected"] = None
            records.append(rec)
    finally:
        shutil.rmtree(base, ignore_errors=True)
    runs = [dict(r, test=rec["test"], source=rec["source"]) for rec in records for r in rec["runs"]]
    summary = {
        "tests": len({r["test"] for r in records}),
        "oo_runs": len(records),
        "checks": len(runs),
        "verdicts": dict(collections.Counter(r["verdict"] for r in runs)),
        "verdicts_by_source": {s: dict(collections.Counter(r["verdict"] for r in runs if r["source"] == s))
                               for s in sorted({r["source"] for r in runs})},
        "agrees_with_w3c": sum(1 for r in runs if r["verdict"] == r["expected"]),
        "contradicts_w3c": sum(1 for r in runs if r["verdict"].startswith("certified")
                               and r["expected"] is not None and r["verdict"] != r["expected"]),
        "refusals_by_check": dict(collections.Counter(str(r.get("failed_check")) for r in runs
                                                      if r["verdict"] == "refused")),
        "completed_by_saturation": sum(1 for r in runs if "saturation" in r.get("closure", "")),
        "oo_answer_vs_w3c": dict(collections.Counter(
            f'{r["kind"]}:{r.get("oo_answer")}' for r in runs
            if "oo_answer" in r and r["expected"] is not None)),
        "hypotheses_route": dict(collections.Counter(str(r.get("hypotheses")) for r in runs
                                                     if r["verdict"].startswith("certified"))),
        "timing_ms": {
            "oo_total": round(sum(rec.get("oo", {}).get("oo_ms", 0) for rec in records), 1),
            "check_total": round(sum(r.get("check_wall_ms", 0) for r in runs), 1),
            "check_max": max((r.get("check_wall_ms", 0) for r in runs), default=0),
        },
        "oo_version": "open-ontologies v2.2.0 (fa0a10f2)",
        "repros": {rec["test"]: {"expected": r["expected"], "oo_answer": r.get("oo_answer"),
                                 "verdict": r["verdict"], "failed_check": r.get("failed_check"),
                                 "detail": r.get("detail"), "not_derived": r.get("not_derived"),
                                 "engine_failing_rules": r.get("engine_failing_rules")}
                   for rec in repros for r in rec["runs"]},
        "oo_profile": PROFILE,
        "pr1_cert_commit": subprocess.run(["git", "-C", ROOT, "rev-parse", "--short", "HEAD"],
                                          capture_output=True, text=True).stdout.strip(),
        "pr1_queries": {
            "checks": len(queries),
            "by_side": {side: dict(collections.Counter(q["verdict"] for q in queries if q["side"] == side))
                        for side in ("oo-derived", "oo-not-derived")},
            "refusals_by_check": dict(collections.Counter(str(q.get("failed_check")) for q in queries
                                                          if q["verdict"] == "refused")),
            "oo_said_no_closure_says_yes": sum(
                1 for q in queries if q["side"] == "oo-not-derived" and q["verdict"] == "refused"
                and "contains every ground triple" in q.get("detail", "")),
            "check_total_ms": round(sum(q.get("check_wall_ms", 0) for q in queries), 1),
        },
    }
    os.makedirs(a.out, exist_ok=True)
    json.dump({"summary": summary, "records": records, "queries": queries, "repros": repros},
              open(os.path.join(a.out, f"corpus-{PROFILE}.json"), "w"), indent=1, sort_keys=True)
    json.dump(summary, open(os.path.join(a.out, f"summary-{PROFILE}.json"), "w"), indent=1, sort_keys=True)
    print(json.dumps(summary, indent=1, sort_keys=True))


if __name__ == "__main__":
    main()
