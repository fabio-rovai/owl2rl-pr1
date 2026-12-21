#!/usr/bin/env python3
"""Extract every table of the pinned W3C documents into cells/<doc>.json.

    python3 extract.py            # all documents
    python3 extract.py rbs ds     # some documents
    python3 extract.py --specs-dir DIR --out-dir DIR

The HTML is read from the specs directory and never written. The output is
deterministic: the same HTML gives the same bytes.
"""

import argparse
import json
import os
import sys

import pinlib


def extract(doc_key, cfg, specs_dir):
    path = os.path.join(specs_dir, os.path.basename(cfg["file"]))
    with open(path, "rb") as f:
        raw = f.read()
    source = raw.decode("utf-8")
    return pinlib.extract_doc(doc_key, cfg, source, pinlib.sha256_bytes(raw))


def dumps(obj):
    return json.dumps(obj, ensure_ascii=False, indent=1) + "\n"


def summary_lines(data):
    out = []
    t_in = [t for t in data["tables"] if t["in_scope"]]
    out.append("%s (%s)" % (data["title"], data["doc"]))
    out.append("  tables: %d extracted, %d pinned; cells: %d; pins: %d" % (
        len(data["tables"]), len(t_in),
        sum(len(t["cells"]) for t in data["tables"]),
        sum(len(t["units"]) for t in t_in)))
    for t in data["tables"]:
        kinds = t["row_kinds"]
        spans = [c for c in t["cells"] if c["rowspan"] > 1 or c["colspan"] > 1]
        out.append("  %-46s %-7s rows=%-3d cond=%-3d hdr=%-2d spacer=%-2d cells=%-4d pins=%-4d spans=%d%s" % (
            t["key"], "PINNED" if t["in_scope"] else "-", t["rows"], kinds.count("condition"),
            kinds.count("header"), kinds.count("spacer"), len(t["cells"]),
            len(t["units"]) if t["in_scope"] else 0, len(spans),
            "  (informative)" if t["informative"] else ""))
    return out


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("docs", nargs="*")
    ap.add_argument("--specs-dir", default=os.path.join(pinlib.ROOT, "specs"))
    ap.add_argument("--out-dir", default=os.path.join(pinlib.ROOT, "cells"))
    args = ap.parse_args(argv)
    cfg = pinlib.load_config()
    keys = args.docs or list(cfg["docs"])
    os.makedirs(args.out_dir, exist_ok=True)
    summary = {}
    lines = []
    for k in keys:
        data = extract(k, cfg["docs"][k], args.specs_dir)
        missing = [s for s in cfg["docs"][k]["scope"] if s not in {t["key"] for t in data["tables"]}]
        if missing:
            print("scope names tables that were not found in %s: %s" % (k, missing), file=sys.stderr)
            return 2
        with open(os.path.join(args.out_dir, k + ".json"), "w", encoding="utf-8") as f:
            f.write(dumps(data))
        summary[k] = {
            "html_sha256": data["html_sha256"],
            "tables": {t["key"]: {"caption": t["caption"], "in_scope": t["in_scope"],
                                  "informative": t["informative"], "rows": t["rows"],
                                  "cells": len(t["cells"]),
                                  "condition_rows": t["row_kinds"].count("condition"),
                                  "pins": len(t["units"]) if t["in_scope"] else 0}
                       for t in data["tables"]},
        }
        lines.extend(summary_lines(data))
    if not args.docs:
        with open(os.path.join(args.out_dir, "summary.json"), "w", encoding="utf-8") as f:
            f.write(dumps(summary))
        with open(os.path.join(args.out_dir, "SUMMARY.txt"), "w", encoding="utf-8") as f:
            f.write("\n".join(lines) + "\n")
    print("\n".join(lines))
    return 0


if __name__ == "__main__":
    sys.exit(main())
