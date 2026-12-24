"""Compare conclusions with hypotheses in the six built Lean libraries.

Run after each library's dependency audit. Never replace a library's inventory.
"""
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
import argparse
import csv
import hashlib
import os
import subprocess

ROOT = Path(__file__).resolve().parents[1]
REPOS = {1: "econometrics-guide", 2: "causal_econometrics_guide", 4: "blog_book"}
BOOKS = {b: Path(os.environ.get(f"BOOK{b}", ROOT if b == 1 else ROOT.parent / repo)).resolve()
         for b, repo in REPOS.items()}
QUERY = (ROOT / "proof-review/statement_check.lean.in").read_text()
JOBS = [
    (1, "EconometricsLean", "", "proofs", "EconometricsLean", "EconometricsLean"),
    (1, "EconometricsLean", "score-clt", "proofs", "ScoreCLT", "ScoreCLT"),
    (2, "CausalEconometricsLean", "", "proof-inventory", "CausalEconometricsLean code.pag", "main pag"),
    (2, "CausalEconometricsLean", "oracle-clt", "proof-inventory", "ProfileInference OracleCLT", "companion"),
    (4, "TopicsLean", "", "theorems", "TopicsLean", ""),
    (4, "TopicsLean", "sampling", "sampling-theorems", "TopicsSampling", ""),
]
CONTROLS = ["reviewField", "reviewDirect", "reviewLet", "reviewData", "reviewDifferent"]


def check(job):
    book, folder, sub, inventory, modules, groups = job
    root = BOOKS[book] / "lean"
    records = {}
    sources = {}
    with (root / "output" / (inventory + ".csv")).open() as stream:
        for row in csv.DictReader(stream):
            if row.get("kind", "public") != "public":
                continue
            if groups and row.get("package", row.get("library")) not in groups.split():
                continue
            name = row["theorem"]
            src = (root / row["source"]).resolve(strict=True)
            line = int(row["line"])
            if src not in sources:
                sources[src] = src.read_text().splitlines()
            decl = sources[src][line - 1].split()
            if (not decl or decl[0] not in {"theorem", "lemma"} or name in records or
                    decl[1].split(".")[-1] != name.split(".")[-1]):
                raise ValueError(f"Check inventory entry {name} at {src}:{line}")
            rel = src.relative_to(root)
            # Book 1 distributes copies of three modules shared by its toolchains.
            if book == 1 and sub and len(rel.parts) == 3:
                shared = root / rel.relative_to(sub)
                if shared.exists() and shared.read_bytes() == src.read_bytes():
                    rel = shared.relative_to(root)
            records[name] = (str(Path(folder) / rel), line)
    if not records:
        raise ValueError(f"No declarations for {modules}")
    imports = "".join(f"import {m}\n" for m in modules.split() + ["Lean"])
    query = imports + QUERY.replace("NAMES", " ".join(records))
    p = subprocess.run(["lake", "env", "lean", "-j1", "--stdin"], input=query,
                       cwd=root / sub, text=True, capture_output=True,
                       env={**os.environ, "LEAN_NUM_THREADS": "1"})
    lines = p.stdout.splitlines()
    errors = [s for s in lines if not s.startswith(("checked ", "direct ", "field ", "scanned "))]
    done = [s[8:] for s in lines if s.startswith("checked ")]
    if p.returncode or errors or done != CONTROLS + list(records):
        raise RuntimeError(f"{modules}: {errors[:12]} {p.stderr[:800]}")
    hits = {}
    for s in lines:
        if s.startswith(("direct ", "field ")):
            kind, name, term = s.split(" ", 2)
            hits.setdefault(name, []).append((kind, term))
    if [','.join(k for k, _ in hits.get(c, [])) for c in CONTROLS] != ["field","direct","direct","field",""]:
        raise ValueError(f"Check positive and negative controls in {modules}")
    result = []
    for name, (src, line) in records.items():
        matches = " | ".join(k + " " + h for k, h in hits.get(name, []))
        result.append((book, modules, src, line, name, matches))
    print(modules, len(records), "checked,", len(hits) - 4, "flagged", flush=True)
    return result


def verify_passages(rows):
    """Check the local text and require each cited declaration to resolve uniquely."""
    with (ROOT / "lean/lean-revisions.tsv").open() as src:
        passages = list(csv.DictReader(src, delimiter="\t"))
    for p in passages:
        path = BOOKS[int(p["book"])] / (p["chapter_file"] + ".qmd")
        lines = path.read_text().splitlines(keepends=True)
        start, end = int(p["first"]), int(p["last"])
        text = "".join(lines[start-1:end]).encode()
        if not (1 <= start <= end <= len(lines)) or hashlib.sha256(text).hexdigest() != p["passage_sha256"]:
            raise ValueError(f"Recheck {path}:{start}-{end}")
        for term in p["declarations"].split():
            hits = {(src, line, name) for b, _, src, line, name, _ in rows
                    if str(b) == p["book"] and name.endswith("." + term)}
            if len(hits) != 1:
                raise ValueError(f"Check reference {term} in {path}: {hits}")
    print(len(passages), "reviewed passages matched their text and declarations")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=3, choices=range(1, 7))
    args = parser.parse_args()
    with ThreadPoolExecutor(args.workers) as pool:
        rows = [row for result in pool.map(check, JOBS) for row in result]
    verify_passages(rows)
    print("Public source locations", {b: len({r[2:4] for r in rows if r[0] == b}) for b in (1,2,4)})
    with (ROOT / "lean/statement-checks.csv").open("w", newline="") as f:
        writer = csv.writer(f)
        writer.writerow(["book","imports","source","line","theorem","direct_match"])
        writer.writerows(rows)
    if any(r[-1] for r in rows):
        raise SystemExit("Inspect the flagged hypotheses in lean/statement-checks.csv")
