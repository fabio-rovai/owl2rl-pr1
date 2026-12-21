"""Extract the OWL 2 RL subset of the W3C OWL 2 test cases.

Usage: python3 -I extract_rl.py <raw_dir> <out_dir> <provenance_json> <retrieval_time> <wayback_time>

Reads the test-case exports downloaded from https://www.w3.org/2009/11/owl-test/
(a W3C archive of http://owl.semanticweb.org/exports/), treats them as data only,
and writes one directory per selected test plus rl/index.json and PROVENANCE.json.
"""
import hashlib
import json
import os
import re
import sys
from collections import Counter

from rdflib import Graph, Literal, Namespace, RDF, URIRef

TEST = Namespace("http://www.w3.org/2007/OWL/testOntology#")
OWL = Namespace("http://www.w3.org/2002/07/owl#")
BASE_URL = "https://www.w3.org/2009/11/owl-test/"
WIKI_PAGE = "http://owl.semanticweb.org/page/"
WAYBACK = {"wayback-20160703": {
    "all.rdf": "https://web.archive.org/web/20160703034201id_/http://owl.semanticweb.org/exports/all.rdf",
    "profile-RL.rdf":
        "https://web.archive.org/web/20160703021155id_/http://owl.semanticweb.org/exports/profile-RL.rdf",
}}

SEMANTIC_TYPES = ["PositiveEntailmentTest", "NegativeEntailmentTest",
                  "ConsistencyTest", "InconsistencyTest"]
ALL_TYPES = SEMANTIC_TYPES + ["ProfileIdentificationTest", "DLSpeciesTest", "FullSpeciesTest",
                              "SyntaxTranslationTest", "TestCase"]

# role -> (functional-syntax predicate, RDF/XML predicate, OWL/XML predicate)
ROLES = {
    "premise": ("fsPremiseOntology", "rdfXmlPremiseOntology", "owlXmlPremiseOntology"),
    "conclusion": ("fsConclusionOntology", "rdfXmlConclusionOntology", "owlXmlConclusionOntology"),
    "nonconclusion": ("fsNonConclusionOntology", "rdfXmlNonConclusionOntology",
                      "owlXmlNonConclusionOntology"),
}


def local(u):
    s = str(u)
    return s.split("#", 1)[1] if "#" in s else s.rsplit("/", 1)[-1]


def sha256(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 16), b""):
            h.update(chunk)
    return h.hexdigest()


def check_dtd(path):
    """Refuse files whose internal DTD declares anything beyond the four namespace entities."""
    with open(path, "rb") as f:
        head = f.read(4096).decode("utf-8", "replace")
    ents = re.findall(r"<!ENTITY\s+(\S+)\s+'([^']*)'\s*>", head)
    decls = re.findall(r"<!(ENTITY|ELEMENT|ATTLIST|NOTATION)", head)
    allowed = {"rdf", "rdfs", "owl", "test"}
    if len(decls) != len(ents) or any(n not in allowed or not v.startswith("http") for n, v in ents):
        raise SystemExit(f"unexpected DTD in {path}: {decls} {ents}")


def load(path):
    check_dtd(path)
    g = Graph()
    g.parse(path, format="xml")
    return g


def negatives(g):
    """Map (subject, property local name) -> set of local names asserted NOT to hold."""
    out = {}
    for npa in g.subjects(RDF.type, OWL.NegativePropertyAssertion):
        s = g.value(npa, OWL.sourceIndividual)
        p = g.value(npa, OWL.assertionProperty)
        o = g.value(npa, OWL.targetIndividual)
        if s is not None and p is not None and o is not None:
            out.setdefault((s, local(p)), set()).add(local(o))
    return out


def text(g, s, pred):
    vals = [v for v in g.objects(s, TEST[pred]) if isinstance(v, Literal)]
    if len(vals) > 1:
        raise SystemExit(f"{s}: {len(vals)} values for {pred}")
    return str(vals[0]) if vals else None


def safe_dir(identifier):
    return re.sub(r"[^A-Za-z0-9._-]", "_", identifier)


def main():
    raw_dir, out_dir, prov_path, retrieval_time, wayback_time = sys.argv[1:6]
    raw_dir = os.path.abspath(raw_dir)
    out_dir = os.path.abspath(out_dir)

    # Provenance for every raw download.
    raw_files = []
    for root, _, files in os.walk(raw_dir):
        for fn in sorted(files):
            p = os.path.join(root, fn)
            rel = os.path.relpath(p, raw_dir)
            sub, name = os.path.split(rel)
            if sub in WAYBACK:
                url = WAYBACK[sub][name]
                when = wayback_time
                note = "comparison only (later live-site export); not used for extraction"
            else:
                url = BASE_URL + ("" if sub == "root" else sub + "/") + name
                when = retrieval_time
                note = "primary input" if rel == os.path.join("root", "all.rdf") else "cross-check input"
            raw_files.append({"local_path": p, "url": url, "retrieved_utc": when, "role": note,
                              "bytes": os.path.getsize(p), "sha256": sha256(p)})
    raw_files.sort(key=lambda r: r["local_path"])

    g = load(os.path.join(raw_dir, "root", "all.rdf"))
    neg = negatives(g)

    # Cross-check status from the per-status exports.
    status_by_export = {}
    for sub in ("approved", "proposed", "extracredit"):
        gs = load(os.path.join(raw_dir, sub, "all.rdf"))
        for s in gs.subjects(RDF.type, TEST.TestCase):
            status_by_export.setdefault(s, set()).add(sub)

    # RL membership per the dedicated profile export, for cross-checking.
    rl_export = set(load(os.path.join(raw_dir, "root", "profile-RL.rdf")).subjects(RDF.type, TEST.TestCase))

    tests = list(g.subjects(RDF.type, TEST.TestCase))
    stats = Counter()
    stats["total_tests"] = len(tests)
    rl_tests, selected, index = [], [], []
    dirs_used = {}
    type_counter_rl_sem = Counter()
    type_counter_kept = Counter()
    status_counter_kept = Counter()
    dropped = []

    for s in sorted(tests, key=str):
        ident = text(g, s, "identifier") or local(s)
        types = sorted(local(t) for t in g.objects(s, RDF.type)
                       if str(t).startswith(str(TEST)) and local(t) != "TestCase")
        profiles = sorted(local(o) for o in g.objects(s, TEST.profile))
        if "RL" not in profiles:
            continue
        rl_tests.append(s)
        sem_types = [t for t in types if t in SEMANTIC_TYPES]
        if not sem_types:
            continue
        for t in sem_types:
            type_counter_rl_sem[t] += 1
        stats["rl_semantic_tests"] += 1

        forms = {}
        for role, (fs_p, rdf_p, owx_p) in ROLES.items():
            fs, rdfxml, owx = text(g, s, fs_p), text(g, s, rdf_p), text(g, s, owx_p)
            if fs is not None or rdfxml is not None or owx is not None:
                forms[role] = {"fs": fs, "rdfxml": rdfxml, "owlxml": owx}
        has_premise = "premise" in forms
        both = has_premise and all(v["fs"] is not None and v["rdfxml"] is not None
                                   for v in forms.values())
        if not both:
            dropped.append({"id": ident, "types": sem_types,
                            "available": {r: [k for k, v in f.items() if v is not None]
                                          for r, f in forms.items()}})
            continue

        d = safe_dir(ident)
        if d in dirs_used:
            raise SystemExit(f"directory collision: {ident} vs {dirs_used[d]}")
        dirs_used[d] = ident
        tdir = os.path.join(out_dir, d)
        os.makedirs(tdir, exist_ok=True)
        files = {}
        for role, f in forms.items():
            for key, ext in (("fs", "ofn"), ("rdfxml", "rdf"), ("owlxml", "owx")):
                if f[key] is not None:
                    fn = f"{role}.{ext}"
                    with open(os.path.join(tdir, fn), "w", encoding="utf-8") as fh:
                        fh.write(f[key])
                    files[f"{role}_{key}"] = os.path.join(d, fn)

        imports = []
        for i, imp in enumerate(sorted(g.objects(s, TEST.importedOntology), key=str), 1):
            entry = {"iri": str(g.value(imp, TEST.importedOntologyIRI))}
            for key, pred, ext in (("fs", "fsInputOntology", "ofn"),
                                   ("rdfxml", "rdfXmlInputOntology", "rdf"),
                                   ("owlxml", "owlXmlInputOntology", "owx")):
                val = text(g, imp, pred)
                if val is not None:
                    fn = f"import-{i}.{ext}"
                    with open(os.path.join(tdir, fn), "w", encoding="utf-8") as fh:
                        fh.write(val)
                    entry[key] = os.path.join(d, fn)
            imports.append(entry)

        status_obj = g.value(s, TEST.status)
        status = local(status_obj).lower() if status_obj is not None else "none"
        exports = sorted(status_by_export.get(s, []))
        if status in ("approved", "proposed", "extracredit") and exports != [status]:
            raise SystemExit(f"{ident}: status {status} but found in exports {exports}")

        entry = {
            "id": ident,
            "dir": d,
            "test_iri": str(s),
            "wiki_page": WIKI_PAGE + local(s),
            "types": types,
            "semantic_types": sem_types,
            "semantics": sorted(local(o) for o in g.objects(s, TEST.semantics)),
            "semantics_not_applicable": sorted(neg.get((s, "semantics"), [])),
            "profiles": profiles,
            "profiles_excluded": sorted(neg.get((s, "profile"), [])),
            "species": sorted(local(o) for o in g.objects(s, TEST.species)),
            "species_excluded": sorted(neg.get((s, "species"), [])),
            "status": status,
            "normative_syntax": sorted(local(o) for o in g.objects(s, TEST.normativeSyntax)),
            "description": text(g, s, "description"),
            "alternative_semantics_test": [str(o) for o in g.objects(s, TEST.alternativeSemanticsTest)],
            "in_profile_RL_export": s in rl_export,
            "source_url": BASE_URL + "all.rdf",
            "files": files,
            "imports": imports,
        }
        index.append(entry)
        for t in sem_types:
            type_counter_kept[t] += 1
        status_counter_kept[status] += 1

    stats["rl_tests_any_type"] = len(rl_tests)
    stats["rl_semantic_tests_with_fs_and_rdf"] = len(index)
    stats["rl_semantic_tests_dropped_missing_form"] = len(dropped)
    stats["profile_RL_export_size"] = len(rl_export)
    stats["rl_tests_missing_from_profile_RL_export"] = len(set(rl_tests) - rl_export)

    with open(os.path.join(out_dir, "index.json"), "w", encoding="utf-8") as fh:
        json.dump(index, fh, indent=2, ensure_ascii=False)
    with open(os.path.join(out_dir, "dropped.json"), "w", encoding="utf-8") as fh:
        json.dump(dropped, fh, indent=2, ensure_ascii=False)

    prov = {
        "description": "W3C OWL 2 Test Cases (OWL WG test repository exports), RL subset extraction",
        "spec": "https://www.w3.org/TR/owl2-test/",
        "repository_pointer": "https://www.w3.org/2009/owl-test-cases",
        "archive": BASE_URL,
        "original_location": "http://owl.semanticweb.org/exports/ (host no longer resolves; "
                             "W3C archive is a wget mirror of it, see raw/root/Makefile)",
        "retrieved_utc": retrieval_time,
        "primary_input": BASE_URL + "all.rdf (all non-rejected tests)",
        "raw_files": raw_files,
        "extraction_script": os.path.abspath(__file__),
        "extraction_script_sha256": sha256(os.path.abspath(__file__)),
        "notes": [
            "Selection: test:profile test:RL and at least one of Positive/NegativeEntailmentTest, "
            "Consistency/InconsistencyTest; kept only if premise and every conclusion/nonconclusion "
            "carry both test:fs* and test:rdfXml* literals in the export.",
            "Functional-syntax text exists in the export only where the test author supplied it "
            "(normative syntax FUNCTIONAL, or both); most WebOnt-derived tests are RDF/XML only. "
            "The wiki's FS views were on-demand conversions by the Manchester OWL Syntax Converter "
            "and were not archived; no converted forms are included here.",
            "NegativeEntailmentTest non-entailed ontologies are written as nonconclusion.ofn/.rdf.",
            "The 2016 Wayback export (493 tests) adds 4 contributed tests and changes the profile "
            "tags of 5 tests (e.g. WebOnt-I5.26-010 loses RL); the set of RL tests with both forms "
            "is the same 40 in both versions. Extraction uses the frozen 2009 W3C archive.",
            "rl/dropped.json lists the RL semantic tests excluded for a missing form.",
        ],
        "stats": dict(stats),
        "rl_semantic_type_counts_before_form_filter": dict(type_counter_rl_sem),
        "kept_type_counts": dict(type_counter_kept),
        "kept_status_counts": dict(status_counter_kept),
    }
    with open(prov_path, "w", encoding="utf-8") as fh:
        json.dump(prov, fh, indent=2, ensure_ascii=False)
    print(json.dumps({k: v for k, v in prov.items() if k in
                      ("stats", "rl_semantic_type_counts_before_form_filter",
                       "kept_type_counts", "kept_status_counts")}, indent=2))


if __name__ == "__main__":
    main()
