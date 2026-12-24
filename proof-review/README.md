# Checking the three Lean libraries

Read the [proof review](https://xiangao.github.io/econometrics-guide/lean/review.html). This check compares the conclusion of each public theorem with its hypotheses and immediate proof fields. Four positive controls and one negative control run under each toolchain. It also checks the reviewed text against the passage hashes and resolves the named theorems.

Keep this clone next to [causal_econometrics_guide](https://github.com/xiangao/causal_econometrics_guide) and [blog_book](https://github.com/xiangao/blog_book). Alternatively set BOOK2 and BOOK4 to their absolute paths. Build each book’s two packages under lean/ with the pinned toolchains. Also run `lake build pag` in Book 2’s lean/ folder. Run the following commands from the root of this repository with Python 3, Lean, Quarto and R available.

```sh
python3 proof-review/audit_statements.py --workers 3
work=$(mktemp -d)
mkdir "$work/proof-review" "$work/lean"
cp proof-review/review.qmd "$work/proof-review/"
cp lean/statement-checks.csv lean/lean-revisions.tsv "$work/lean/"
quarto render "$work/proof-review/review.qmd"
cp "$work/proof-review/review.html" lean/review.html
quarto render
```

The [inventory](../lean/statement-checks.csv) counts three shared Book 1 modules under both toolchains. The report counts each source location once. The [passage register](../lean/lean-revisions.tsv) states the assumptions and limitations of the individual claims. A clean comparison still allows logically equivalent assumptions or incompatible premises.
