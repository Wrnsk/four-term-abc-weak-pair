# Review guide

Status: frozen research snapshot, not submitted.  This file tells a
reviewer what is claimed, what is not, and which questions are useful.

## What this repository contains

- **`n=4`**: PSM's unconditional four-term abc bound (their
  Theorem 1.6), formalized in a generalized `(α,D)` form.  This is
  **not** a new proof of `n=4`; the underlying theorem is PSM's, and
  the Lean version assumes their Theorem 2.2 as the only axiom.
- **`n=5`**: a conditional reduction.  The `H`-off nonzero-small-pair
  case reduces to the quadratic radical estimate `H1_2`; the `z=0`
  case reduces to `H1_0_2`; the `H`-on-pair case is linear.
- **Lean**: `lean/FourTermABC`, 6743 jobs, no `sorry`; the only
  mathematical axiom is `theorem_2_2` (PSM Theorem 2.2).
- **Project R**: a data report on the squarefull part of `2^a+3^b`;
  empirical, not a proof of `rad(2^a+3^b) >= H^{1-ε}`.

## What is **not** claimed

- No proof of abc, no unconditional `n=5`.
- `H1_2` and `H1_0_2` are open and may be false.
- abc does **not** imply `H1_2`/`H1_0_2`: abc is a lower bound on
  `rad(abc)`, while `H1_2` is an upper bound on `rad(ab)`.
- Project R does not prove any asymptotic radical bound.
- The public AI-assisted abc claims of December 2026 are unverified;
  see `POSTSCRIPT.md`.

## Specific questions for a reviewer

1. **`n=4` `(α,D)` extension.**  Is the generalization of PSM
   Theorem 1.6 correct?  Are `EalphaD`, the absorption step, and the
   `D(H)` budget uniform in the tuple?
2. **H-off reduction.**  Is the divided triple
   `(aq,bq,sq)` and the PSM application in `N5HOff.lean` correct?
   Do the inputs `|s|<H` and `2|s|<=H`, together with the derived
   `|b|<=2H` and `|s|<=|b|`, suffice for `c'_le_twoH` and the
   smallness bound?
3. **`H1_2`/`H1_0_2`.**  Are they genuinely open?  Is there a known
   family violating them, or a known theorem implying them?  Is the
   claim that abc would imply the Project R lower bound, not `H1_2`,
   correct?
4. **`H1_poly`.**  Is
   `F(C R^A) <= C_A(C) F(R)` for fixed `A >= 1` correct, and does
   `H1_A` really replace `H1_2` with only the constant changing?
5. **Project R.**  Are the lower-bound records and the scaling table
   methodologically sound?  Is there a known family with
   `Z(H)=H/rad(H) ~ H^δ` for fixed `δ > 0`?
6. **Lean.**  Any declaration depending on an axiom other than
   `theorem_2_2`, or any mismatch between the paper statement and the
   Lean statement?

## Reproduction

```
cd lean
lake build FourTermABC
```

Expected: 6743 jobs, no `sorry`.  PDFs:

- `paper/main.pdf` (9 pages)
- `paper/formalization_note.pdf` (3 pages)
- `paper/project_R_report.pdf` (3 pages)

Data:

```
python computations/search_squarefull_2_3.py 300 200 300 400
```

## Useful feedback

Concrete errors, missing cases, false statements, gaps in the Lean
interfaces, or known counterexamples.  General difficulty remarks are
not actionable; the repository does not claim abc or an autonomous AI
result.
