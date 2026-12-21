#!/usr/bin/env python3
"""Untrusted: the finite literal table for `pr1-cert check`.

Input: the JSON that `pr1-cert graph` prints (its "lits", "datatypes" and
"defined" fields). Output: {"lits": [[lex, dt, class|null]...],
"ndt": [[dt, bool]...], "vs": [[lex, dt, datatype]...]}.

A literal's class is an integer naming its data value under the OWL 2
datatype map (Structural Specification, section 4), or null when the
lexical form is not in the lexical space. Two literals get the same class
exactly when this script computes the same value for them. "vs" lists, for
each literal with a value and each datatype in NDT, the pairs whose value is
in that datatype's value space. NDT holds the RL datatypes other than
rdfs:Literal; datatypes defined by DatatypeDefinition are listed as not in
NDT, and any other datatype is left out, so `mapOK` refuses it.

Nothing here is checked by Lean beyond what `LitTable.Agrees` quantifies
over: the verdicts hold for every datatype map that agrees with this table.
The script's reading of XSD is what a user trusts when applying a verdict to
the OWL 2 datatype map itself.

Usage: littable.py GRAPH.json OUT.json
"""
import json
import math
import re
import struct
import sys
from datetime import datetime, timedelta, timezone
from fractions import Fraction

RDF = "http://www.w3.org/1999/02/22-rdf-syntax-ns#"
RDFS = "http://www.w3.org/2000/01/rdf-schema#"
XSD = "http://www.w3.org/2001/XMLSchema#"
PLAIN = RDF + "PlainLiteral"
LITERAL = RDFS + "Literal"

INT_RANGES = {
    "integer": (None, None),
    "nonNegativeInteger": (0, None),
    "nonPositiveInteger": (None, 0),
    "positiveInteger": (1, None),
    "negativeInteger": (None, -1),
    "long": (-2**63, 2**63 - 1),
    "int": (-2**31, 2**31 - 1),
    "short": (-2**15, 2**15 - 1),
    "byte": (-2**7, 2**7 - 1),
    "unsignedLong": (0, 2**64 - 1),
    "unsignedInt": (0, 2**32 - 1),
    "unsignedShort": (0, 2**16 - 1),
    "unsignedByte": (0, 2**8 - 1),
}

STRING_TYPES = ["string", "normalizedString", "token", "language", "Name", "NCName",
                "NMTOKEN"]

NAME_START = r"A-Za-z_:À-ÖØ-öø-˿Ͱ-ͽͿ-῿-⁰-↏Ⰰ-⿯、-퟿豈-﷏ﷰ-�"
NAME_CHAR = NAME_START + r"\-.0-9·̀-ͯ‿-⁀"
RE_NAME = re.compile(f"^[{NAME_START}][{NAME_CHAR}]*$")
RE_NCNAME = re.compile(f"^[{NAME_START.replace(':', '')}][{NAME_CHAR.replace(':', '')}]*$")
RE_NMTOKEN = re.compile(f"^[{NAME_CHAR}]+$")
RE_LANG = re.compile(r"^[a-zA-Z]{1,8}(-[a-zA-Z0-9]{1,8})*$")
RE_INT = re.compile(r"^[+-]?[0-9]+$")
RE_DEC = re.compile(r"^[+-]?([0-9]+(\.[0-9]*)?|\.[0-9]+)$")
RE_FLOAT = re.compile(r"^([+-]?([0-9]+(\.[0-9]*)?|\.[0-9]+)([eE][+-]?[0-9]+)?|[+-]?INF|NaN)$")
RE_HEX = re.compile(r"^([0-9a-fA-F]{2})*$")
RE_DT = re.compile(r"^(-?[0-9]{4,})-([0-9]{2})-([0-9]{2})T([0-9]{2}):([0-9]{2}):([0-9]{2})(\.[0-9]+)?(Z|[+-][0-9]{2}:[0-9]{2})?$")


def is_normalized(s):
    return not any(c in s for c in "\r\n\t")


def is_token(s):
    return is_normalized(s) and not s.startswith(" ") and not s.endswith(" ") and "  " not in s


def string_in(name, s):
    if name == "string":
        return True
    if name == "normalizedString":
        return is_normalized(s)
    if name == "token":
        return is_token(s)
    if name == "language":
        return is_token(s) and bool(RE_LANG.match(s))
    if name == "Name":
        return bool(RE_NAME.match(s))
    if name == "NCName":
        return bool(RE_NCNAME.match(s))
    if name == "NMTOKEN":
        return bool(RE_NMTOKEN.match(s))
    return False


def ws_collapse(s):
    return " ".join(s.split())


def parse_float(lex, double):
    if not RE_FLOAT.match(lex):
        return None
    t = lex.replace("INF", "inf")
    v = float(t)
    if not double and not math.isnan(v) and not math.isinf(v):
        v = struct.unpack("f", struct.pack("f", v))[0] if abs(v) < 3.5e38 else math.copysign(math.inf, v)
    if math.isnan(v):
        return ("nan",)
    return (v,)


def parse_datetime(lex, stamp):
    m = RE_DT.match(lex.strip())
    if not m:
        return None
    y, mo, d, h, mi, s, frac, tz = m.groups()
    if tz is None and stamp:
        return None
    try:
        y, mo, d, h, mi, s = int(y), int(mo), int(d), int(h), int(mi), int(s)
        if not (1 <= y <= 9999):
            return None
        extra = timedelta(0)
        if h == 24 and mi == 0 and s == 0 and not (frac and int(frac[1:] or "0")):
            h, extra = 0, timedelta(days=1)
        base = datetime(y, mo, d, h, mi, s) + extra
    except ValueError:
        return None
    fr = Fraction(frac) if frac else Fraction(0)
    if tz is None:
        return ("local", base.isoformat(), fr)
    off = timedelta(0) if tz == "Z" else (1 if tz[0] == "+" else -1) * timedelta(hours=int(tz[1:3]), minutes=int(tz[4:6]))
    return ("utc", (base - off).isoformat(), fr)


def value(lex, dt):
    """The value of a literal as a hashable key, and the datatypes of NDT whose
    value space contains it, or None when the literal is ill-typed or its
    datatype is not one this script knows."""
    if dt == PLAIN:
        i = lex.rfind("@")
        if i < 0:
            return None
        body, tag = lex[:i], lex[i + 1:]
        if tag == "":
            return string_value(body)
        if not RE_LANG.match(tag):
            return None
        return (("lang", body, tag.lower()), [PLAIN])
    if not dt.startswith(XSD):
        if dt == RDF + "XMLLiteral":
            return (("xml", lex), [RDF + "XMLLiteral"])
        return None
    name = dt[len(XSD):]
    if name in INT_RANGES or name == "decimal":
        t = lex.strip()
        if name == "decimal":
            if not RE_DEC.match(t):
                return None
            v = Fraction(t if not t.startswith(".") and not t.startswith("-.") and not t.startswith("+.") else t.replace(".", "0.", 1))
        else:
            if not RE_INT.match(t):
                return None
            v = Fraction(int(t))
            lo, hi = INT_RANGES[name]
            if (lo is not None and v < lo) or (hi is not None and v > hi):
                return None
        return (("real", v), real_spaces(v))
    if name in STRING_TYPES:
        s = lex if name == "string" else (lex.translate({9: 32, 10: 32, 13: 32}) if name == "normalizedString" else ws_collapse(lex))
        if not string_in(name, s):
            return None
        return string_value(s)
    if name in ("float", "double"):
        v = parse_float(lex.strip(), name == "double")
        if v is None:
            return None
        return ((name,) + v, [dt])
    if name == "boolean":
        t = lex.strip()
        if t in ("true", "1"):
            return (("bool", True), [dt])
        if t in ("false", "0"):
            return (("bool", False), [dt])
        return None
    if name == "hexBinary":
        t = lex.strip()
        if not RE_HEX.match(t):
            return None
        return (("hex", bytes.fromhex(t)), [dt])
    if name == "base64Binary":
        import base64
        import binascii
        try:
            b = base64.b64decode("".join(lex.split()), validate=True)
        except (binascii.Error, ValueError):
            return None
        return (("b64", b), [dt])
    if name == "anyURI":
        return (("uri", ws_collapse(lex)), [dt])
    if name in ("dateTime", "dateTimeStamp"):
        v = parse_datetime(lex, name == "dateTimeStamp")
        if v is None:
            return None
        spaces = [XSD + "dateTime"] + ([XSD + "dateTimeStamp"] if v[0] == "utc" else [])
        return (("dt",) + v, spaces)
    return None


def string_value(s):
    return (("string", s), [PLAIN] + [XSD + n for n in STRING_TYPES if string_in(n, s)])


def real_spaces(v):
    out = [XSD + "decimal"]
    if v.denominator == 1:
        n = v.numerator
        for name, (lo, hi) in INT_RANGES.items():
            if (lo is None or n >= lo) and (hi is None or n <= hi):
                out.append(XSD + name)
    return out


def main():
    g = json.load(open(sys.argv[1], encoding="utf-8"))
    lits, seen = [], set()
    for lex, dt in g["lits"]:
        if (lex, dt) not in seen:
            seen.add((lex, dt))
            lits.append((lex, dt))
    defined = set(g.get("defined", []))
    rl = [d for d in g["datatypes"]]
    ndt, nseen = [], set()
    for d in rl:
        if d in nseen:
            continue
        nseen.add(d)
        if d in defined:
            ndt.append([d, False])
        elif d == LITERAL:
            ndt.append([d, False])
        elif d in RL_NDT:
            ndt.append([d, True])
    classes, out_lits, vs = {}, [], []
    for lex, dt in lits:
        v = value(lex, dt)
        if v is None:
            out_lits.append([lex, dt, None])
            continue
        key, spaces = v
        k = classes.setdefault(key, len(classes))
        out_lits.append([lex, dt, k])
        for d in spaces:
            vs.append([lex, dt, d])
    json.dump({"lits": out_lits, "ndt": ndt, "vs": vs}, open(sys.argv[2], "w", encoding="utf-8"))


RL_NDT = set([RDF + "PlainLiteral", RDF + "XMLLiteral"] +
             [XSD + n for n in ["decimal", "float", "double", "boolean", "hexBinary",
                                "base64Binary", "anyURI", "dateTime", "dateTimeStamp"]] +
             [XSD + n for n in INT_RANGES] + [XSD + n for n in STRING_TYPES])

if __name__ == "__main__":
    main()
