"""Check the companion index against the article and the saved Lean report."""
import argparse
import csv
from pathlib import Path
import re
from collections import Counter

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
TEX = HERE / "erdos_szemeredi_sum_product_conjecture.tex"
TYPE_REPORT = HERE / "Types.txt"
INDEX = HERE / "theorems.tsv"
GUIDE = HERE / "INDEX.md"
ENVIRONMENTS = r"theorem|lemma|corollary|proposition"
THEOREM = re.compile(r"\\begin\{(" + ENVIRONMENTS + r")\}(.*?)\\end\{\1\}", re.S)
HEADER = "chapter result label role declaration module source".split()
FINAL = (
    "IndependentResults.erdos_szemeredi", "IndependentResults.mixed",
    "IndependentResults.iterated", "IndependentResults.integers",
)
NAME = r"[A-Za-z_][A-Za-z_0-9'.]*"


def check(condition, message):
    if not condition:
        raise ValueError(message)


def read(path):
    return path.read_text(encoding="utf-8")


def references(tex):
    # This is a check for the explicit macros and counters in this manuscript,
    # not an interpreter for arbitrary TeX. Compare to the .aux for live numbers.
    text = tex.split(r"\begin{document}", 1)[1]
    text = re.sub(r"(?<!\\)%[^\n]*", "", text)
    labels = re.findall(r"\\label\{([^{}]+)\}", text)
    repeated = [x for x, n in Counter(labels).items() if n != 1]
    check(not repeated, f"duplicate labels {repeated}")
    refs = set(re.findall(r"\\(?:eqref|ref|pageref)\{([^{}]+)\}", text))
    check(refs <= set(labels), f"unresolved labels {refs - set(labels)}")
    citations = {x.strip() for b in re.findall(r"\\cite(?:\[[^\]]*\])?\{([^{}]+)\}", text)
                 for x in b.split(",")}
    bib = re.findall(r"\\bibitem\{([^{}]+)\}", text)
    check(citations == set(bib) and len(bib) == len(citations), "bibliography mismatch")
    doc = read(GUIDE)
    sections = list(re.finditer(r"^\\section\{([^{}]+)\}\\label\{([^{}]+)\}", text, re.M))
    check(len(sections) == text.count(r"\section{") == 8, "expected eight sections")
    meta = []
    for i, section in enumerate(sections, 1):
        check(f"## Section {i}\n\n**{section[1]}**" in doc, f"wrong section heading at {i}")
        chunk = text[section.end():sections[i].start() if i < len(sections) else None]
        blocks = list(THEOREM.finditer(chunk))
        expected = len(re.findall(r"\\begin\{(?:" + ENVIRONMENTS + r")\}", chunk))
        check(expected == len(blocks) > 0, f"theorem markup mismatch in Section {i}")
        for ordinal, block in enumerate(blocks, 1):
            number = f"{i}.{ordinal}"
            head = re.match(r"\[([^\]]+)\]\\label\{([^{}]+)\}", block[2])
            check(head, f"missing theorem title or label at {number}")
            title = head[1].replace(r"Erd\H{o}s--Szemer\'edi", "Erdős–Szemerédi").replace("--", "–")
            line = tex.count("\n", 0, tex.index(r"\begin{document}")) + 1
            line += text.count("\n", 0, section.end() + block.start())
            meta.append((str(i), number, head[2], block[1], title, line))
        meta.append((str(i), "", section[2], "text", "", 0))
    meta.append(("A", "", "sec:formal", "text", "", 0))

    # Each block in the companion index gives an ordered list of declarations.
    # The article itself contains no formal declaration names.
    marker = re.compile(r"^\*\*(\d+\.\d+|Support)\*\* `([^`]+)`$", re.M)
    marks = list(marker.finditer(doc))
    check(len(marks) == len(meta), "wrong number of declaration groups")
    tables = re.findall(r"^\| (?:Theorem|Lemma|Proposition|Corollary) .+$", doc, re.M)
    check(sum(bool(row[1]) for row in meta) == len(tables) == 126, "wrong number of numbered results")
    out, row = [], 0
    for j, ((section, number, label, kind, title, line), mark) in enumerate(zip(meta, marks)):
        check((mark[1], mark[2]) == (number or "Support", label), f"wrong group for {label}")
        end = marks[j+1].start() if j+1 < len(marks) else len(doc)
        group = doc[mark.end():end]
        entries = re.findall(r"^- \[`(" + NAME + r")`\]\(\.\./([^)]+)\)", group, re.M)
        names = [n for n, _ in entries]
        check(names and len(set(names)) == len(names), f"empty group or repeated name for {label}")
        if number:
            table = tables[row].split(" | ")
            first, last = len(out) + 2, len(out) + len(names) + 1
            span = f"#L{first}" + (f"-L{last}" if first != last else "")
            check(len(table) == 5 and table[0] == f"| {kind.capitalize()} {number}"
                  and table[1].isdigit() and int(table[1]) > 0
                  and table[2] == f"[{title}]({TEX.name}#L{line})"
                  and table[3] == f"[`{names[0]}`](../{entries[0][1]})"
                  and table[4] == f"[{len(names)}](theorems.tsv{span}) |",
                  f"statement or index links changed at {number}")
            row += 1
        for name, source in entries:
            out.append([section, number, label, kind, name, source])
    check([r[4] for r in out if r[0] == "1" and r[1]] == list(FINAL),
          "the four principal references changed")
    return out


def compare_aux(aux, refs):
    actual = {lab: (n, p) for lab, n, p in re.findall(
        r"\\newlabel\{([^{}]+)\}\{\{([^{}]+)\}\{(\d+)\}", read(aux))}
    pages = dict(re.findall(r"^\| \w+ (\d+\.\d+) \| (\d+) \|", read(GUIDE), re.M))
    for _, number, label, _, _, _ in refs:
        if number:
            check(actual.get(label) == (number, pages[number]), f"printed number or page mismatch for {label}")


def check_index(refs):
    with INDEX.open(encoding="utf-8", newline="") as f:
        header, *rows = csv.reader(f, delimiter="\t")
    check(header == HEADER and len(rows) == len(refs), "index size or header mismatch")
    owners = {}
    for line, (data, ref) in enumerate(zip(rows, refs), 2):
        check(len(data) == 7 and data[:5] + [data[6]] == ref, f"index mismatch on line {line}, expected {ref}")
        name, module, path = data[4:]
        check(re.fullmatch(NAME, name) and re.fullmatch(NAME, module), f"invalid identifier {data}")
        check(not module.startswith("OAI") and ".." not in module, f"unexpected module {module}")
        check(path == "lean/" + module.replace(".", "/") + ".lean" and (ROOT / path).is_file(),
              f"invalid source location {path}")
        check(owners.setdefault(name, module) == module, f"inconsistent module for {name}")
    return owners


def report(text, owners, refs):
    end = re.search(r"^Assumptions across the cited declarations: propext, Classical.choice, Quot.sound\n"
                    r"PASS (\d+) distinct declarations, including (\d+) theorems\s*\Z", text, re.M)
    check(end and int(end[1]) == len(owners), "missing or incomplete type report")
    pattern = re.compile(r"^(theorem|definition|declaration) (" + NAME + r")  \[(" + NAME + r")\]\n", re.M)
    matches = list(pattern.finditer(text, 0, end.start()))
    check([m[2] for m in matches] == list(owners), "missing, repeated or unexpected declaration")
    check(sum(m[1] == "theorem" for m in matches) == int(end[2]), "incorrect theorem count")
    actual = {}
    for i, m in enumerate(matches):
        stop = matches[i+1].start() if i+1 < len(matches) else end.start()
        check(owners[m[2]] == m[3] and text[m.end():stop].strip(), f"type mismatch for {m[2]}")
        actual[m[2]] = (m[1], text[m.start():stop].strip())
    for _, n, _, _, name, *_ in refs:
        check(not n or actual[name][0] == "theorem", f"{name} is not a theorem")
    return actual


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--aux", type=Path, help="compare printed numbers and pages from a fresh LaTeX build")
    parser.add_argument("--types", type=Path, default=TYPE_REPORT, help="compare a fresh Lean report with Types.txt")
    parser.add_argument("--show", help="print declaration types by theorem number, TeX label or Lean name")
    args = parser.parse_args()
    refs = references(read(TEX))
    owners = check_index(refs)
    types = report(read(args.types), owners, refs)
    if args.types.resolve() != TYPE_REPORT.resolve():
        saved = report(read(TYPE_REPORT), owners, refs)
        changed = [name for name in types if types[name] != saved[name]]
        check(not changed, f"printed declaration types differ for {changed}")
    if args.aux:
        compare_aux(args.aux, refs)
    count = len({row[1] for row in refs if row[1]})
    print(f"PASS {count} numbered results, {len(owners)} declarations, {len(set(owners.values()))} modules")
    if args.show:
        selected = dict.fromkeys(d for _, n, lab, _, d, _ in refs if args.show in (n, lab, d))
        check(selected, f"unknown number, label or name {args.show}")
        for name in selected:
            print()
            print(types[name][1])


if __name__ == "__main__":
    main()
