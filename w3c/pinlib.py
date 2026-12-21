"""Shared code for w3c-pinned: HTML table extraction, text normalisation,
pin (unit) construction, canonical docstrings, and a Lean structure reader.

Python 3 standard library only.
"""

import hashlib
import json
import os
import re
from html.parser import HTMLParser

ROOT = os.path.dirname(os.path.abspath(__file__))
NORMALISATION = "w3c-pinned/1"

VOID = {"br", "img", "hr", "wbr", "input", "meta", "link", "col", "area", "base", "source"}
BLOCK = {"p", "div", "li", "ul", "ol", "blockquote", "dl", "dt", "dd", "pre",
         "table", "tr", "h1", "h2", "h3", "h4", "h5", "h6", "section"}
BREAK = "\x00"
WS = re.compile(r"\s+")


def sha256_bytes(b):
    return hashlib.sha256(b).hexdigest()


def sha256_text(s):
    return sha256_bytes(s.encode("utf-8"))


def load_config(root=ROOT):
    with open(os.path.join(root, "config.json"), encoding="utf-8") as f:
        return json.load(f)


# ---------------------------------------------------------------------------
# Rendering: mini DOM -> normalised visible text
# ---------------------------------------------------------------------------

class Node:
    __slots__ = ("tag", "attrs", "children")

    def __init__(self, tag, attrs):
        self.tag = tag
        self.attrs = attrs
        self.children = []


def _render(node, out):
    if isinstance(node, str):
        out.append(node)
        return
    tag = node.tag
    if tag == "br":
        out.append(BREAK)
        return
    if tag in ("sub", "sup"):
        inner = []
        for ch in node.children:
            _render(ch, inner)
        text = WS.sub(" ", "".join(inner).replace(BREAK, " ")).strip()
        out.append(("_{" if tag == "sub" else "^{") + text + "}")
        return
    if tag in BLOCK:
        out.append(BREAK)
    for ch in node.children:
        _render(ch, out)
    if tag in BLOCK:
        out.append(BREAK)


def render_text(node):
    """Normalised visible text of a cell (rules documented in README.md):

    1. character and entity references are decoded (html.parser, HTML5 table);
    2. <br> and block boundaries (p, div, li, ...) become line breaks;
    3. <sub>X</sub> becomes _{X} and <sup>X</sup> becomes ^{X};
    4. every other tag is dropped and its text kept;
    5. inside a line, every run of Unicode whitespace (U+00A0 included)
       becomes one U+0020; lines are stripped; empty lines are dropped;
       lines are joined with U+000A.
    """
    out = []
    if isinstance(node, Node):
        for ch in node.children:
            _render(ch, out)
    else:
        _render(node, out)
    lines = []
    for seg in "".join(out).split(BREAK):
        seg = WS.sub(" ", seg).strip()
        if seg:
            lines.append(seg)
    return "\n".join(lines)


def node_ids(node):
    ids = []

    def walk(n):
        if isinstance(n, str):
            return
        if "id" in n.attrs and n.attrs["id"]:
            ids.append(n.attrs["id"])
        for ch in n.children:
            walk(ch)

    walk(node)
    return ids


def ruletable_lines(node):
    """Lines of a cell split only at <br> (and block) boundaries. Same
    normalisation as render_text; used for RDF 1.1 axiomatic-triple cells."""
    return render_text(node).split("\n") if render_text(node) else []


# ---------------------------------------------------------------------------
# HTML table extraction
# ---------------------------------------------------------------------------

class _Cell:
    def __init__(self, tag, attrs, start):
        self.tag = tag
        self.attrs = attrs
        self.start = start
        self.end = None
        self.root = Node(tag, attrs)
        self.stack = [self.root]


class _Table:
    def __init__(self, attrs, start, heading, informative, container_id, ordinal):
        self.attrs = attrs
        self.start = start
        self.end = None
        self.heading = heading
        self.informative = informative
        self.container_id = container_id
        self.ordinal = ordinal
        self.rows = []          # list of list of _Cell
        self.caption = None     # Node
        self.cap_stack = None
        self.cell = None
        self.depth_nested = 0


class TableParser(HTMLParser):
    def __init__(self, source):
        super().__init__(convert_charrefs=True)
        self.source = source
        self.line_starts = [0]
        for m in re.finditer("\n", source):
            self.line_starts.append(m.end())
        self.tables = []
        self.table = None
        self.nested_tables = 0
        self.headings = {}
        self.in_heading = None
        self.heading_buf = []
        self.section_stack = []   # list of bool (informative)
        self.div_stack = []       # list of id or None
        self.ordinal = 0
        self.inner_tags = {}

    # absolute offset of the current event
    def _pos(self):
        line, col = self.getpos()
        return self.line_starts[line - 1] + col

    def _end_of_tag(self, start):
        return self.source.index(">", start) + 1

    def _heading_text(self):
        parts = [self.headings[k] for k in ("h1", "h2", "h3", "h4", "h5", "h6") if k in self.headings]
        return parts

    def _close_cell(self, pos):
        t = self.table
        if t is not None and t.cell is not None:
            t.cell.end = pos
            t.cell = None

    # -- events --
    def handle_starttag(self, tag, attrs):
        attrs = {k: (v if v is not None else "") for k, v in attrs}
        pos = self._pos()
        if self.table is None:
            if tag in ("h1", "h2", "h3", "h4", "h5", "h6"):
                self.in_heading = tag
                self.heading_buf = []
            elif tag == "section":
                cls = attrs.get("class", "").split()
                self.section_stack.append("informative" in cls)
            elif tag == "div":
                self.div_stack.append(attrs.get("id"))
            elif tag == "table":
                cls = attrs.get("class", "").split()
                if attrs.get("id") == "toc" or "toc" in cls:
                    self.table = _Table(attrs, pos, None, False, None, None)
                    self.table.skip = True
                    return
                self.ordinal += 1
                heads = self._heading_text()
                informative = any(self.section_stack) or any("(Informative)" in h for h in heads)
                container = self.div_stack[-1] if self.div_stack else None
                self.table = _Table(attrs, pos, heads[-1] if heads else None,
                                    informative, container, self.ordinal)
                self.table.skip = False
            return
        t = self.table
        if tag == "table":
            self.nested_tables += 1
            t.depth_nested += 1
            if t.cell is not None:
                self._add_inner(tag, attrs)
            return
        if t.depth_nested:
            if t.cell is not None:
                self._add_inner(tag, attrs)
            return
        if tag == "caption":
            t.caption = Node("caption", attrs)
            t.cap_stack = [t.caption]
            return
        if tag == "tr":
            self._close_cell(pos)
            t.rows.append([])
            return
        if tag in ("td", "th"):
            self._close_cell(pos)
            if not t.rows:
                t.rows.append([])
            c = _Cell(tag, attrs, pos)
            t.rows[-1].append(c)
            t.cell = c
            return
        if tag in ("tbody", "thead", "tfoot"):
            self._close_cell(pos)
            return
        if t.cell is not None:
            self._add_inner(tag, attrs)
        elif t.cap_stack is not None:
            n = Node(tag, attrs)
            t.cap_stack[-1].children.append(n)
            if tag not in VOID:
                t.cap_stack.append(n)

    def _add_inner(self, tag, attrs):
        c = self.table.cell
        if not self.table.skip:
            self.inner_tags[tag] = self.inner_tags.get(tag, 0) + 1
        n = Node(tag, attrs)
        c.stack[-1].children.append(n)
        if tag not in VOID:
            c.stack.append(n)

    def handle_startendtag(self, tag, attrs):
        self.handle_starttag(tag, attrs)
        if tag not in VOID:
            self.handle_endtag(tag)

    def handle_endtag(self, tag):
        pos = self._pos()
        if self.table is None:
            if tag == self.in_heading:
                lvl = self.in_heading
                self.headings[lvl] = WS.sub(" ", "".join(self.heading_buf)).strip()
                for deeper in ("h1", "h2", "h3", "h4", "h5", "h6"):
                    if deeper > lvl and deeper in self.headings:
                        del self.headings[deeper]
                self.in_heading = None
            elif tag == "section" and self.section_stack:
                self.section_stack.pop()
            elif tag == "div" and self.div_stack:
                self.div_stack.pop()
            return
        t = self.table
        if tag == "table":
            if t.depth_nested:
                t.depth_nested -= 1
                if t.cell is not None:
                    self._end_inner(tag)
                return
            self._close_cell(pos)
            t.end = self._end_of_tag(pos)
            if not t.skip:
                self.tables.append(t)
            self.table = None
            return
        if t.depth_nested:
            if t.cell is not None:
                self._end_inner(tag)
            return
        if tag == "caption":
            t.cap_stack = None
            return
        if tag in ("td", "th"):
            if t.cell is not None and t.cell.tag == tag:
                t.cell.end = self._end_of_tag(pos)
                t.cell = None
            return
        if tag in ("tr", "tbody", "thead", "tfoot"):
            self._close_cell(pos)
            return
        if t.cell is not None:
            self._end_inner(tag)
        elif t.cap_stack is not None:
            for i in range(len(t.cap_stack) - 1, 0, -1):
                if t.cap_stack[i].tag == tag:
                    del t.cap_stack[i:]
                    break

    def _end_inner(self, tag):
        st = self.table.cell.stack
        for i in range(len(st) - 1, 0, -1):
            if st[i].tag == tag:
                del st[i:]
                return

    def handle_data(self, data):
        if self.table is None:
            if self.in_heading:
                self.heading_buf.append(data)
            return
        t = self.table
        if t.cell is not None:
            t.cell.stack[-1].children.append(data)
        elif t.cap_stack is not None:
            t.cap_stack[-1].children.append(data)


def _int_attr(attrs, name):
    v = attrs.get(name)
    if v is None or v.strip() == "":
        return 1
    try:
        return int(v)
    except ValueError:
        return 1


def slug(text):
    s = re.sub(r"[^a-z0-9]+", "_", text.lower()).strip("_")
    return s


def table_key(naming, caption, ordinal):
    m = re.match(r"Table\s+([0-9]+(?:\.[0-9]+)?)", caption or "")
    if naming == "number" and m:
        return "t" + m.group(1).replace(".", "_"), m.group(1)
    if naming == "caption" and caption:
        return slug(caption), (m.group(1) if m else None)
    return "table%d" % ordinal, (m.group(1) if m else None)


def struct_name(key):
    if re.match(r"t[0-9]", key):
        return "T" + key[1:]
    return "".join(p[:1].upper() + p[1:] for p in key.split("_"))


CONNECTIVES = {"iff", "if", "then"}


def extract_doc(doc_key, cfg, source, raw_sha256=None):
    """Extract every table of one document. Returns the JSON-able dict."""
    p = TableParser(source)
    p.feed(source)
    p.close()
    tables = []
    seen = set()
    for t in p.tables:
        caption = render_text(t.caption).replace("\n", " ") if t.caption is not None else ""
        key, number = table_key(cfg["table_naming"], caption, t.ordinal)
        if key in seen:
            raise SystemExit("duplicate table key %s in %s" % (key, doc_key))
        seen.add(key)
        tables.append(_build_table(doc_key, cfg, source, t, key, number, caption))
    return {
        "doc": doc_key,
        "title": cfg["title"],
        "url": cfg["url"],
        "file": cfg["file"],
        "html_sha256": raw_sha256 or sha256_text(source),
        "normalisation": NORMALISATION,
        "tables": tables,
        "nested_tables": p.nested_tables,
        "inner_tags": dict(sorted(p.inner_tags.items())),
    }


def _build_table(doc_key, cfg, source, t, key, number, caption):
    nrows = len(t.rows)
    # grid placement (HTML table model, rowspan/colspan)
    occupied = {}
    cells = []
    for r, row in enumerate(t.rows, 1):
        c = 1
        for cell in row:
            while (r, c) in occupied:
                c += 1
            rs = _int_attr(cell.attrs, "rowspan")
            cs = _int_attr(cell.attrs, "colspan")
            if rs == 0 or r + rs - 1 > nrows:
                rs = nrows - r + 1
            if cs < 1:
                cs = 1
            rec = {
                "row": r, "col": c, "rowspan": rs, "colspan": cs,
                "tag": cell.tag, "_cell": cell,
            }
            for dr in range(rs):
                for dc in range(cs):
                    occupied[(r + dr, c + dc)] = rec
            cells.append(rec)
            c += cs
    width = max([c for (_, c) in occupied] or [0])
    for rec in cells:
        cell = rec["_cell"]
        frag = source[cell.start:cell.end]
        rec["text"] = render_text(cell.root)
        rec["html"] = frag
        rec["html_sha256"] = sha256_text(frag)
        rec["text_sha256"] = sha256_text(rec["text"])
        rec["anchors"] = node_ids(cell.root)
        rec["class"] = cell.attrs.get("class", "")
        rec["covers_rows"] = list(range(rec["row"], rec["row"] + rec["rowspan"]))
    # row classification and block headers
    context = None
    colheads = {}
    block_anchor = None
    units = []
    has_header = False
    has_connective = False
    row_kinds = {}
    for r in range(1, nrows + 1):
        slots = []
        for c in range(1, width + 1):
            rec = occupied.get((r, c))
            if rec is not None and (not slots or slots[-1] is not rec):
                if rec not in slots:
                    slots.append(rec)
        own = [x for x in slots if x["row"] == r]
        spanned = [x for x in slots if x["row"] != r]
        nonempty = [x for x in slots if x["text"]]
        if not nonempty:
            kind = "spacer"
        elif not spanned and all(x["tag"] == "th" for x in own if x["text"]):
            kind = "header"
        else:
            kind = "condition"
        row_kinds[r] = kind
        for x in own:
            if kind == "header":
                x["role"] = "header"
            elif kind == "spacer":
                x["role"] = "spacer"
            else:
                x["role"] = "connective" if x["tag"] == "th" else "condition"
        if kind == "spacer":
            context, colheads, block_anchor = None, {}, None
            continue
        if kind == "header":
            has_header = True
            ne = [x for x in own if x["text"]]
            anchors = [a for x in own for a in x["anchors"]]
            if anchors:
                block_anchor = anchors[0]
            if len(ne) == 1 and ne[0]["col"] == 1 and ne[0]["colspan"] >= width:
                context = ne[0]["text"]
            else:
                colheads = {}
                for x in own:
                    for dc in range(x["colspan"]):
                        colheads[x["col"] + dc] = x["text"] or None
            continue
        if any(x["tag"] == "th" for x in slots):
            has_connective = True
        for x in slots:
            if x["row"] == r:
                x["column_header"] = _header_for(colheads, x)
                x["context"] = context
        units.append({"row": r, "slots": slots, "context": context,
                      "colheads": dict(colheads), "block_anchor": block_anchor})
    for rec in cells:
        rec.setdefault("role", "spacer")
        rec.setdefault("column_header", None)
        rec.setdefault("context", None)
    # unit construction
    table_anchor = t.attrs.get("id") or t.container_id
    built = []
    for u in units:
        built.extend(_units_for_row(doc_key, cfg, key, u, has_header, has_connective,
                                    table_anchor))
    for b in built:
        b["text"] = unit_body(doc_key, cfg, caption, b)
        b["sha256"] = sha256_text(b["text"])
    out_cells = []
    for i, rec in enumerate(cells):
        rec["index"] = i
    for rec in cells:
        out_cells.append({k: rec[k] for k in (
            "index", "row", "col", "rowspan", "colspan", "covers_rows", "tag", "role",
            "class", "column_header", "context", "anchors", "text", "text_sha256",
            "html", "html_sha256")})
    for b in built:
        b["cells"] = [s["index"] for s in b.pop("_slots")]
    return {
        "key": key,
        "number": number,
        "caption": caption,
        "ordinal": t.ordinal,
        "struct": struct_name(key),
        "in_scope": key in cfg["scope"],
        "informative": t.informative,
        "section": t.heading,
        "anchor": table_anchor,
        "html_sha256": sha256_text(source[t.start:t.end]),
        "rows": nrows,
        "width": width,
        "row_kinds": [row_kinds[r] for r in range(1, nrows + 1)],
        "cells": out_cells,
        "units": built,
    }


def _header_for(colheads, x):
    hs = []
    for dc in range(x["colspan"]):
        h = colheads.get(x["col"] + dc)
        if h and h not in hs:
            hs.append(h)
    return " / ".join(h.replace("\n", " ") for h in hs) if hs else None


def _units_for_row(doc_key, cfg, key, u, has_header, has_connective, table_anchor):
    r = u["row"]
    own = [x for x in u["slots"] if x["row"] == r]
    anchored = [x for x in own if x["anchors"]]
    base = {"row": r, "context": u["context"], "line": None, "cell_col": None}
    # layout-grid rule: several independently anchored cells, no headers, no connectives
    if (len(anchored) >= 2 and len({x["anchors"][0] for x in anchored}) == len(anchored)
            and not has_header and not has_connective):
        res = []
        for x in own:
            if not x["text"]:
                continue
            b = dict(base)
            b["id"] = "%s_r%d_c%d" % (key, r, x["col"])
            b["cell_col"] = x["col"]
            b["anchor"] = x["anchors"][0] if x["anchors"] else (u["block_anchor"] or table_anchor)
            b["_slots"] = [x]
            b["_lines"] = None
            res.append(b)
        return res
    # RDF 1.1 rule-table rule: one unit per line of a single ruletable cell
    if (cfg.get("split_ruletable_lines") and len(u["slots"]) == 1
            and "ruletable" in u["slots"][0]["class"].split()):
        x = u["slots"][0]
        lines = x["text"].split("\n")
        res = []
        for i, ln in enumerate(lines, 1):
            b = dict(base)
            b["id"] = "%s_r%d_l%d" % (key, r, i)
            b["line"] = i
            b["lines_total"] = len(lines)
            b["anchor"] = x["anchors"][0] if x["anchors"] else (u["block_anchor"] or table_anchor)
            b["_slots"] = [x]
            b["_lines"] = [ln]
            res.append(b)
        return res
    b = dict(base)
    b["id"] = "%s_r%d" % (key, r)
    anchors = [a for x in own for a in x["anchors"]]
    b["anchor"] = anchors[0] if anchors else (u["block_anchor"] or table_anchor)
    b["_slots"] = u["slots"]
    b["_lines"] = None
    return [b]


def _label(x, r):
    col = "c%d" % x["col"] if x["colspan"] == 1 else "c%d-%d" % (x["col"], x["col"] + x["colspan"] - 1)
    attrs = []
    if x["tag"] == "th":
        attrs.append("th")
    if x["rowspan"] > 1:
        attrs.append("spans r%d-r%d" % (x["row"], x["row"] + x["rowspan"] - 1))
    lab = col + (" (" + ", ".join(attrs) + ")" if attrs else "")
    if x.get("column_header"):
        lab += " [" + x["column_header"] + "]"
    return lab


def _kv(label, text):
    lines = text.split("\n") if text else [""]
    out = [(label + ": " + lines[0]).rstrip()]
    for ln in lines[1:]:
        out.append("| " + ln)
    return out


def unit_body(doc_key, cfg, caption, b):
    """Canonical text of a pin, without the trailing sha256 line."""
    src = cfg["url"] + ("#" + b["anchor"] if b["anchor"] else "")
    out = ["pin: %s %s" % (doc_key, b["id"]),
           "source: " + src,
           "table: " + caption]
    if b["line"] is not None:
        out.append("row: %d, line %d of %d" % (b["row"], b["line"], b["lines_total"]))
    elif b["cell_col"] is not None:
        out.append("row: %d, cell c%d" % (b["row"], b["cell_col"]))
    else:
        out.append("row: %d" % b["row"])
    if b["context"]:
        out.extend(_kv("context", b["context"]))
    if b["_lines"] is not None:
        out.extend(_kv(_label(b["_slots"][0], b["row"]), b["_lines"][0]))
    else:
        for x in b["_slots"]:
            out.extend(_kv(_label(x, b["row"]), x["text"]))
    return "\n".join(out)


def pin_docstring_lines(unit):
    return unit["text"].split("\n") + ["sha256: " + unit["sha256"]]


def table_docstring_lines(doc, table):
    n = len([u for u in table["units"]])
    return [
        "%s, %s" % (doc["title"], table["caption"]),
        "source: " + doc["url"] + ("#" + table["anchor"] if table["anchor"] else ""),
        "section: " + (table["section"] or ""),
        "informative: " + ("yes" if table["informative"] else "no"),
        "table-html-sha256: " + table["html_sha256"],
        "pins: %d" % n,
    ]


def canonical_doc(text):
    """Canonical form of a Lean docstring body: each line stripped of leading
    and trailing whitespace, empty lines dropped."""
    return [ln.strip() for ln in text.split("\n") if ln.strip()]


# ---------------------------------------------------------------------------
# Lean structure reader (text level)
# ---------------------------------------------------------------------------

IDENT = r"[A-Za-z_À-ɏͰ-Ͽ][A-Za-z0-9_'!?À-ɏͰ-Ͽ₀-₉]*"


def _scan_comments(src):
    """Yield (start, end, kind) for every comment: 'doc' (/-- -/), 'mod' (/-! -/),
    'block' (/- -/), 'line' (--). Nesting of block comments is respected, and
    string literals are skipped."""
    i, n = 0, len(src)
    res = []
    while i < n:
        ch = src[i]
        if ch == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            i = j + 1
            continue
        if src.startswith("/-", i):
            kind = "doc" if src.startswith("/--", i) and not src.startswith("/--/", i) else (
                "mod" if src.startswith("/-!", i) else "block")
            depth, j = 1, i + 2
            while j < n and depth:
                if src.startswith("/-", j):
                    depth += 1
                    j += 2
                elif src.startswith("-/", j):
                    depth -= 1
                    j += 2
                else:
                    j += 1
            res.append((i, j, kind))
            i = j
            continue
        if src.startswith("--", i):
            j = src.find("\n", i)
            j = n if j < 0 else j
            res.append((i, j, "line"))
            i = j
            continue
        i += 1
    return res


def _blank_comments(src, comments):
    chars = list(src)
    for (s, e, _k) in comments:
        for k in range(s, e):
            if chars[k] != "\n":
                chars[k] = " "
    return "".join(chars)


def read_lean_structures(src):
    """Return a list of structures, each {name, line, params, doc, fields:[...]},
    each field {name, line, doc, statement, doc_span}. Text-level reader: it
    finds `structure X ... where` blocks and fields at the block's field
    indentation. Doc comments are attached to the declaration that follows."""
    comments = _scan_comments(src)
    blank = _blank_comments(src, comments)
    line_starts = [0] + [m.end() for m in re.finditer("\n", src)]

    def line_of(off):
        lo, hi = 0, len(line_starts) - 1
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if line_starts[mid] <= off:
                lo = mid
            else:
                hi = mid - 1
        return lo + 1

    docs = [(s, e) for (s, e, k) in comments if k == "doc"]

    def doc_before(off):
        # the doc comment whose end is followed only by whitespace up to off
        best = None
        for (s, e) in docs:
            if e <= off and src[e:off].strip() == "":
                best = (s, e)
        if best is None:
            return None, None
        s, e = best
        return src[s + 3:e - 2], best

    lines = blank.split("\n")
    structs = []
    i = 0
    struct_re = re.compile(r"^(\s*)structure\s+(" + IDENT + r")\b(.*)$")
    while i < len(lines):
        m = struct_re.match(lines[i])
        if not m:
            i += 1
            continue
        indent0 = len(m.group(1))
        name = m.group(2)
        start_line = i + 1
        # header may continue until 'where'
        header = m.group(3)
        j = i
        while " where" not in (" " + lines[j]) and not lines[j].rstrip().endswith("where"):
            j += 1
            if j >= len(lines):
                break
            header += " " + lines[j].strip()
        params = header.split(" where")[0].strip() if " where" in " " + header else header.strip()
        sdoc, _ = doc_before(line_starts[i] + len(m.group(1)))
        body_start = j + 1
        k = body_start
        field_indent = None
        fields = []
        while k < len(lines):
            ln = lines[k]
            if ln.strip() == "":
                k += 1
                continue
            ind = len(ln) - len(ln.lstrip())
            if ind <= indent0:
                break
            if field_indent is None:
                field_indent = ind
            if ind == field_indent:
                fm = re.match(r"^\s*(" + IDENT + r")\s*(:|\(|\{|\[|⦃)", ln)
                if fm and fm.group(1) not in ("deriving",):
                    off = line_starts[k] + ind
                    fdoc, span = doc_before(off)
                    fields.append({"name": fm.group(1), "line": k + 1, "doc": fdoc,
                                   "doc_span": span, "_off": off})
            k += 1
        end_off = line_starts[k] if k < len(line_starts) else len(src)
        for a, f in enumerate(fields):
            nxt = fields[a + 1]["_off"] if a + 1 < len(fields) else end_off
            if a + 1 < len(fields) and fields[a + 1]["doc_span"]:
                nxt = min(nxt, fields[a + 1]["doc_span"][0])
            stmt = blank[f["_off"]:nxt]
            colon = stmt.find(":")
            f["statement"] = WS.sub(" ", stmt[colon + 1:] if colon >= 0 else stmt).strip()
            del f["_off"]
        structs.append({"name": name, "line": start_line, "params": params, "doc": sdoc,
                        "fields": fields})
        i = k
    return structs
