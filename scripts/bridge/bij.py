#!/usr/bin/env python3
"""Untrusted: propose a bijection between the blank nodes of OO's asserted
graph and those of RDF(O1), for `pr1-cert check --bij`.

Input: OO's asserted.tsv (one N-Triples term per column) and the JSON that
`pr1-cert graph` prints (its "rdf1" field, blank nodes `_:n0`, `_:n1`, ...).
Output: one line `OO-label TAB _:nK` per blank node. The search is colour
refinement followed by backtracking; `pr1-cert` checks the result
(injective, onto the blank nodes of RDF(O1), and the decoded asserted graph
equal to RDF(O1) as a set), so a wrong proposal is refused, not trusted.

Exit 0 with the bijection, 1 when none exists (the message says why).

Usage: bij.py ASSERTED.tsv GRAPH.json OUT.tsv
"""
import json
import re
import sys

RDF = "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
PLAIN = RDF + "PlainLiteral"
LIT = re.compile(r'^"((?:[^"\\]|\\.)*)"(?:@([A-Za-z0-9\-]+)|\^\^<([^>]*)>)?$')


def unescape(s):
    out, i = [], 0
    while i < len(s):
        c = s[i]
        if c == "\\" and i + 1 < len(s):
            n = s[i + 1]
            if n in "tbnrf\"'\\":
                out.append({"t": "\t", "b": "\b", "n": "\n", "r": "\r", "f": "\f"}.get(n, n))
                i += 2
                continue
            if n == "u":
                out.append(chr(int(s[i + 2:i + 6], 16)))
                i += 6
                continue
            if n == "U":
                out.append(chr(int(s[i + 2:i + 10], 16)))
                i += 10
                continue
        out.append(c)
        i += 1
    return "".join(out)


def canon(t):
    """A term as `pr1-cert` decodes it: blank, IRI, or (lexical form, datatype)."""
    if t.startswith("_:"):
        return ("b", t)
    if t.startswith("<"):
        return ("i", t[1:-1])
    m = LIT.match(t)
    if not m:
        return ("?", t)
    lex, lang, dt = unescape(m.group(1)), m.group(2), m.group(3)
    if dt is None:
        return ("l", lex + "@" + (lang or ""), PLAIN)
    return ("l", lex, dt)


def split_nt(line):
    """Split an N-Triples line `s p o .` into its three terms."""
    terms, i, s = [], 0, line.strip()
    while len(terms) < 3:
        while s[i] == " ":
            i += 1
        if s[i] == '"':
            j = i + 1
            while s[j] != '"':
                j += 2 if s[j] == "\\" else 1
            j += 1
            while j < len(s) and s[j] != " ":
                j += 1
        else:
            j = s.index(" ", i)
        terms.append(s[i:j])
        i = j
    return terms


def refine(triples, blanks, colour):
    """Colour refinement: a blank node's new colour is its old colour and the
    multiset of its triples with the other blank nodes replaced by their
    colours."""
    while True:
        sig = {b: [colour[b]] for b in blanks}
        for t in triples:
            view = tuple(("B", colour[x[1]]) if x[0] == "b" else x for x in t)
            for pos, x in enumerate(t):
                if x[0] == "b":
                    sig[x[1]].append((pos, view))
        keys = {b: (sig[b][0], tuple(sorted(map(repr, sig[b][1:])))) for b in blanks}
        names = {k: i for i, k in enumerate(sorted(set(map(repr, keys.values()))))}
        new = {b: names[repr(keys[b])] for b in blanks}
        if len(set(new.values())) == len(set(colour.values())):
            return new
        colour = new


def main():
    asserted = [tuple(canon(x) for x in line.rstrip("\n").split("\t"))
                for line in open(sys.argv[1], encoding="utf-8") if line.strip()]
    g = json.load(open(sys.argv[2], encoding="utf-8"))
    ours = [tuple(canon(x) for x in split_nt(l)) for l in g["rdf1"]]
    oset = set(ours)
    if len(set(asserted)) != len(oset):
        print(f"{len(set(asserted))} asserted triples against {len(oset)} in RDF(O1)", file=sys.stderr)
    ab = sorted({x[1] for t in asserted for x in t if x[0] == "b"})
    ob = sorted({x[1] for t in ours for x in t if x[0] == "b"})
    if len(ab) != len(ob):
        print(f"{len(ab)} blank nodes asserted against {len(ob)} in RDF(O1)", file=sys.stderr)
        sys.exit(1)
    # joint colour refinement over the disjoint union of the two graphs
    tag_a = {b: ("A", b) for b in ab}
    tag_o = {b: ("O", b) for b in ob}

    def lift(ts, tag):
        return [tuple(("b", tag[x[1]]) if x[0] == "b" else x for x in t) for t in ts]
    both = lift(asserted, tag_a) + lift(ours, tag_o)
    nodes = list(tag_a.values()) + list(tag_o.values())

    def solve(colour):
        colour = refine(both, nodes, colour)
        classes = {}
        for n in nodes:
            classes.setdefault(colour[n], ([], []))[0 if n[0] == "A" else 1].append(n)
        if any(len(a) != len(o) for a, o in classes.values()):
            return None
        open_ = [(c, a, o) for c, (a, o) in classes.items() if len(a) > 1]
        if not open_:
            m = {a[0][1]: o[0][1] for a, o in classes.values()}
            mapped = {tuple(("b", m[x[1]]) if x[0] == "b" else x for x in t) for t in asserted}
            return m if mapped == oset else None
        c, a, o = min(open_, key=lambda e: len(e[1]))
        fresh = max(colour.values()) + 1
        for cand in o:
            trial = dict(colour)
            trial[a[0]] = fresh
            trial[cand] = fresh
            r = solve(trial)
            if r is not None:
                return r
        return None
    m = solve({n: 0 for n in nodes})
    if m is None:
        # The graphs differ in triples without blank nodes; match the blank
        # structure without them, so that pr1-cert names the difference.
        ga = {t for t in asserted if all(x[0] != "b" for x in t)}
        go = {t for t in ours if all(x[0] != "b" for x in t)}
        if ga != go:
            asserted = [t for t in asserted if t not in ga - go]
            ours = [t for t in ours if t not in go - ga]
            oset = set(ours)
            both[:] = lift(asserted, tag_a) + lift(ours, tag_o)
            m = solve({n: 0 for n in nodes})
            if m is not None:
                print(f"bijection found after setting aside {len(ga - go)} asserted and "
                      f"{len(go - ga)} RDF(O1) triples without blank nodes", file=sys.stderr)
    if m is None:
        print("no bijection makes the asserted graph equal to RDF(O1)", file=sys.stderr)
        sys.exit(1)
    with open(sys.argv[3], "w", encoding="utf-8") as f:
        for a in ab:
            f.write(f"{a}\t{m[a]}\n")


if __name__ == "__main__":
    main()
