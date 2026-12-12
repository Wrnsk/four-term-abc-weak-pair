# Release v1.8.0 (cumulative, 2026-12-13)

Frozen snapshot of the four-term abc weak-pair project.

## What is in the paper

`paper/main.pdf` (9 pages) contains:

- PSM's unconditional `n=4` bound (Pasten--Sepulveda-Manso,
  Theorem 1.6, proved via their Theorem 2.2), in an `(α,D)` parameter
  extension; this is not a new proof of `n=4`;
- a conditional `n=5` theorem:
  - `H` on the small pair: linear, no H1_2;
  - `H` off the small pair: conditional on the uniform quadratic
    H1_2 `rad(ab) <= C R^2`;
  - `z=0`: conditional on the auxiliary H1_0_2;
- the `(W)` lemma, the H1_2 wall, the Lean formalization scope, and
  open problems.

This is **not** an unconditional proof of `n=5`, and it is **not** a
proof of H1_2 or H1_0_2.  Both remain open (and may be false).

Postscript: see `POSTSCRIPT.md` for the December 2026 abc claims and
why they do not change the frozen status of this release.

Additional reports:

- `CRITIQUE.md`: review guide with the specific open questions.
- `paper/formalization_note.pdf` (3 pages): what the Lean development
  proves and which inputs remain.
- `paper/project_R_report.pdf` (3 pages): data on the squarefull part
  of `2^a+3^b`; not a proof of `rad(2^a+3^b)>=H^{1-epsilon}`.

## Lean artifact

`lean/` builds with Lean 4.37.0-rc1 and the pinned Mathlib revision:

```
cd lean
lake build
```

Result: **6743 jobs**, no `sorry`; the only unproved axiom is
`theorem_2_2` (`FourTermABC/Theorem22.lean`).

Key modules:

- `FourTermABC/N5HOff.lean` — H-off divided triple, PSM triple,
  application of Theorem 2.2, absorption, power-form absorption,
  linear and H1_2-type radical interfaces, `ofTerms`/`ofTuple`.
- `FourTermABC/N5UniformTuple.lean` — uniform H-off tuple wrapper.
- `FourTermABC/N5HOnPair.lean` — H-on five-term wrapper.
- `FourTermABC/N5ZeroPair.lean` — reduced `z=0` wrapper.
- `FourTermABC/N5TupleAlphaD.lean` — final pair-level `(alpha,D)`
  divided-pair core.

The H-off chain is formalized conditional on the following inputs,
which are stated explicitly and not proved in Lean:

- the small-pair bound `|s| <= H / exp(EalphaD)`;
- the `D` budget `D(H) <= (log H)^(tau-eta)`;
- the growth bound `log_2^* H + 1 <= (log H)^(eta/2)`;
- the radical input: linear `rad(aq*bq) <= R`, or H1_2-type
  `rad(aq*bq) <= C R^2` for the quadratic wrapper.

The construction of `HOffData` from a concrete five-term tuple still
takes the size facts `|s|<H` and `2|s|<=H` as inputs.

## Reproduction

Paper (MiKTeX/TeX Live, run twice):

```
cd paper
pdflatex main.tex
pdflatex main.tex
```

Lean:

```
cd lean
lake build
```

## Documentation

- `README.md` — project status, results, file map, open problems.
- `paper/main.tex` — paper source.
- `notes/59_H_off_formalization_plan.md` — H-off formalization details.
- `notes/39_F_quadratic_comparison.md` — H1_2/F comparison.
- `notes/40_H1_2_obstruction.md` — why H1_2 is a wall.

## Honest scope

The value of this release is:

1. PSM's unconditional `n=4` result (Theorem 1.6);
2. a verified reduction of the `n=5` H-off case to explicit analytic
   inputs;
3. a Lean formalization of that reduction, with no hidden `sorry`.
