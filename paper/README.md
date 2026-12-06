# Paper draft

This directory contains a LaTeX skeleton for the project.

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
- Theorem B (conditional \(n=5\)): conditional on H1_2 and the
  monotonicity lemma; the latter is proved in `notes/49`.
- Lean formalization: conditional and uniform in the tuple, but not a
  proof of H1_2.
