# Paper draft

This directory contains the LaTeX sources and PDFs for the project.

- `main.tex` — title, abstract, main theorems, the `(W)` lemma,
  the H1_2 wall, formalization status, and open problems.
- The draft is deliberately **conditional**: it does not claim H1_2 or
  abc.

## Build

```
pdflatex main.tex
pdflatex main.tex
```

The bibliography is inline, so no BibTeX run is needed.

## Status

- Theorem A (\(n=4\) weakening): full paper proof in Section 3,
  following the reduction and absorption of notes 04, 08, 14.
- Theorem B (conditional \(n=5\)): full proof for nonzero small pair.
  The `H`-on-pair orientation is linear and does not use H1_2; the
  `H`-off-pair orientation is conditional on the uniform H1_2.  The
  `(W)` lemma is used by the Lean certificate; the paper proof uses
  PSM Theorem 2.2 directly.
- Lean formalization: uniform in the tuple, takes the H1_2 inequality
  `R'≤C0R^2` plus monotonicity of `F`; not a proof of H1_2.  Lean
  covers the `H`-off-pair, `z≠0` orientation (uniform) and a reduced
  `H`-on-pair triple (with the sign analysis as an input), in the
  `(W)` case `α=1/2`, `D=1`.
