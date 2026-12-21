#!/usr/bin/env python3
"""Untrusted front end: OWL 2 functional-style syntax to the JSON that
`pr1-cert` decodes into `OwlRlPr1.Full.Ontology`.

Output: {"header": [iri, version|null] | null, "imports": [...],
"anns": [annotation...], "axioms": [{"anns": [...], "ax": node}, ...]}
where a node is {"f": name, "x": [node...]}, {"g": [node...]} for an
unnamed group (the property lists of HasKey), {"i": full IRI},
{"l": [lexical form, datatype IRI]}, {"a": node ID} or {"n": integer}.
Literals follow the structural specification: "abc" is "abc@"^^rdf:PlainLiteral
and "abc"@en is "abc@en"^^rdf:PlainLiteral.

Usage: fs2json.py IN.ofn [OUT.json]
"""
import json
import re
import sys

RDF = "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
STD_PREFIXES = {
    "rdf": RDF,
    "rdfs": "http://www.w3.org/2000/01/rdf-schema#",
    "xsd": "http://www.w3.org/2001/XMLSchema#",
    "owl": "http://www.w3.org/2002/07/owl#",
}

TOKEN = re.compile(r'''
    (?P<ws>\s+|\#[^\n]*)
  | (?P<lp>\()
  | (?P<rp>\))
  | (?P<eq>=)
  | (?P<dtsep>\^\^)
  | (?P<iri><[^>]*>)
  | (?P<lit>"(?:[^"\\]|\\.)*")
  | (?P<lang>@[A-Za-z]+(?:-[A-Za-z0-9]+)*)
  | (?P<node>_:[A-Za-z0-9_\-.]+)
  | (?P<num>[0-9]+(?![A-Za-z_:]))
  | (?P<pname>[A-Za-z_][A-Za-z0-9_\-.]*:[^\s()"=<>]*|:[^\s()"=<>]*)
  | (?P<kw>[A-Za-z][A-Za-z0-9]*)
''', re.X)


def tokenize(src):
    pos = 0
    out = []
    while pos < len(src):
        m = TOKEN.match(src, pos)
        if not m:
            raise ValueError(f"cannot tokenise at {pos}: {src[pos:pos + 40]!r}")
        kind = m.lastgroup
        if kind != "ws":
            out.append((kind, m.group(kind)))
        pos = m.end()
    return out


def unescape(s):
    out = []
    i = 0
    while i < len(s):
        c = s[i]
        if c == "\\" and i + 1 < len(s):
            out.append(s[i + 1])
            i += 2
        else:
            out.append(c)
            i += 1
    return "".join(out)


class Parser:
    def __init__(self, toks):
        self.t = toks
        self.i = 0
        self.prefixes = dict(STD_PREFIXES)

    def peek(self, k=0):
        return self.t[self.i + k] if self.i + k < len(self.t) else (None, None)

    def next(self):
        tok = self.peek()
        self.i += 1
        return tok

    def expect(self, kind, val=None):
        k, v = self.next()
        if k != kind or (val is not None and v != val):
            raise ValueError(f"expected {kind} {val or ''}, got {k} {v}")
        return v

    def iri(self, tok):
        k, v = tok
        if k == "iri":
            return v[1:-1]
        if k == "pname":
            pre, _, local = v.partition(":")
            if pre not in self.prefixes:
                raise ValueError(f"unknown prefix {pre!r}")
            return self.prefixes[pre] + local
        raise ValueError(f"expected an IRI, got {k} {v}")

    def term(self):
        k, v = self.peek()
        if k == "lp":
            self.next()
            args = []
            while self.peek()[0] != "rp":
                args.append(self.term())
            self.next()
            return {"g": args}
        if k == "kw":
            name = self.next()[1]
            self.expect("lp")
            args = []
            while self.peek()[0] != "rp":
                args.append(self.term())
            self.next()
            return {"f": name, "x": args}
        if k in ("iri", "pname"):
            return {"i": self.iri(self.next())}
        if k == "node":
            return {"a": self.next()[1][2:]}
        if k == "num":
            return {"n": int(self.next()[1])}
        if k == "lit":
            lex = unescape(self.next()[1][1:-1])
            if self.peek()[0] == "dtsep":
                self.next()
                return {"l": [lex, self.iri(self.next())]}
            if self.peek()[0] == "lang":
                return {"l": [lex + "@" + self.next()[1][1:], RDF + "PlainLiteral"]}
            return {"l": [lex + "@", RDF + "PlainLiteral"]}
        raise ValueError(f"unexpected token {k} {v}")

    def document(self):
        while self.peek() == ("kw", "Prefix"):
            self.next()
            self.expect("lp")
            k, v = self.next()
            if k != "pname" or not v.endswith(":"):
                raise ValueError(f"bad prefix name {v}")
            self.expect("eq")
            full = self.iri(self.next())
            self.expect("rp")
            self.prefixes[v[:-1]] = full
        self.expect("kw", "Ontology")
        self.expect("lp")
        header = None
        if self.peek()[0] in ("iri", "pname"):
            oiri = self.iri(self.next())
            viri = None
            if self.peek()[0] in ("iri", "pname"):
                viri = self.iri(self.next())
            header = [oiri, viri]
        imports, anns, axioms = [], [], []
        while self.peek()[0] != "rp":
            node = self.term()
            if node.get("f") == "Import":
                imports.append(node["x"][0]["i"])
            elif node.get("f") == "Annotation" and not axioms:
                anns.append(node)
            else:
                xs = node["x"]
                k = 0
                while k < len(xs) and xs[k].get("f") == "Annotation":
                    k += 1
                axioms.append({"anns": xs[:k], "ax": {"f": node["f"], "x": xs[k:]}})
        self.next()
        return {"header": header, "imports": imports, "anns": anns, "axioms": axioms}


def strip_annotation(ann):
    """Annotation( anns AP value ): split nested annotations off."""
    xs = ann["x"]
    k = 0
    while k < len(xs) and xs[k].get("f") == "Annotation":
        k += 1
    return {"anns": [strip_annotation(a) for a in xs[:k]], "ap": xs[k], "v": xs[k + 1]}


def normalise(doc):
    doc["anns"] = [strip_annotation(a) for a in doc["anns"]]
    for ax in doc["axioms"]:
        ax["anns"] = [strip_annotation(a) for a in ax["anns"]]
    return doc


def main():
    src = open(sys.argv[1], encoding="utf-8").read()
    doc = normalise(Parser(tokenize(src)).document())
    out = json.dumps(doc, indent=1, ensure_ascii=False)
    if len(sys.argv) > 2:
        open(sys.argv[2], "w", encoding="utf-8").write(out)
    else:
        print(out)


if __name__ == "__main__":
    main()
