# Econometrics Guide in Lean

Read the [efficiency review](https://xiangao.github.io/econometrics-guide/lean/review.html#book-one). The [GMM example](EconometricsLean/GmmEquality.lean) verifies all eight outcomes, the two coefficient maps and the equality of limiting covariance matrices. [Efficiency](EconometricsLean/Efficiency.lean) gives the general variance comparison. [Panel](EconometricsLean/Panel.lean) gives the Hausman covariance identity.

The [inventory](output/proofs.csv) includes 1,012 distinct public declarations. Some files are checked in both packages. The scalar AR(2) theorem in [ScoreCLT](score-clt/ScoreCLT.lean) assumes the joint score and slope limit and consistent studentization. The multivariable application remains a numerical check.

## Building the proofs

Use the Lean toolchain selected by each folder. From this directory run

```sh
lake exe cache get
lake build
cd score-clt
lake exe cache get
lake build
```

The two manifests pin mathlib separately. The inventories record axiom dependencies. Interpreting each theorem also requires comparing the hypotheses with the chapter.
