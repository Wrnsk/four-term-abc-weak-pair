# Status and next-project assessment

This note separates what is finished, what is missing, and what a new
project could realistically aim at.

## 1. Finished

- `n=4` weakening: full paper proof in `paper/main.tex`, Section 3.
- Conditional `n=5` theorem: statement and reduction; Lean formalization
  with a uniform constant.
- `(W)` monotonicity: paper proof in note 49.
- H1_2 no-go for the square family: note 54.
- URC dossier: separate repository, frozen at v0.1.5.

## 2. Remaining in the current project

### Paper

1. Section 4 is still a sketch of the `n=5` reduction: it states the
   external theorem, H1_2, and the `F` comparison, but does not write
   the full T-return and the small-pair transfer.
2. The formalization appendix is a reference to the Lean repository,
   not a self-contained statement of the verified theorem.
3. References, acknowledgements, and a final proofread.

### Lean

1. The five-term sum, coprimality, and max hypotheses are unused; the
   theorem is effectively a divided-triple statement.
2. `R'=C₀R²` is an exact natural-number equality; the paper has an
   inequality.
3. `MonotoneOn (Wscale τ)` is assumed, not derived from note 49.
4. `z=0` and the `H`-on-pair case are not formalized.

### Mathematics

1. **H1_2** (`rad(ab)≤CR²`): open, likely false.  The square family is
   impossible (note 54); odd perfect powers remain.
2. **H1_0_2** (`z=0`): another URC-type estimate, open and likely
   false.
3. **No-small-pair / `n≥6`**: abc-hard.
4. **H-on-pair**: conditional reduction in note 06, not formalized.

## 3. Can a new project solve abc?

No current project can honestly promise abc.  The reason is structural:

- H1_2 is **stronger** than abc on the URC family; a proof of abc would
  not give H1_2.
- H1_2 is probably false; a disproof would require squarefree values
  for `2^a+3^b`, which is a separate hard problem.
- The remaining `n≥6` case is full abc territory.

A new project would need one of the following mechanisms:

1. **Uniform S-unit radical-ratio theorem.**  A polynomial-in-rank
   bound for `rad` of a sum of two `S`-units.  This would prove H1_2
   and be a major abc-adjacent result.
2. **Squarefree values for exponential sequences.**  A lower bound for
   `rad(2^a+3^b)` strong enough to disprove H1_2.  This is a
   squarefree-values project.
3. **Effective abc / Vojta.**  A different field; no concrete route
   from the current notes.

Without one of these, a new repository would only reorganize the same
wall.

## 4. Recommendation

1. Finish the current paper and Lean statement first.  This is 1-2
   sessions of work and gives a clean deliverable.
2. If starting a new project, choose **uniform S-unit radical ratios**
   as the explicit target, not "prove abc".  Success would prove H1_2;
   failure would still produce a useful no-go map.
3. Do not start a project whose only plan is to retry CRT or
   squarefree heuristics; those barriers are already documented.

## 5. Honest bottom line

The current project is an `abcd`-adjacent result: a weakened `n=4`
theorem, a conditional `n=5` theorem, a paper proof of `(W)`, and a
Lean formalization.  It is not a path to abc.  abc needs a new
arithmetic mechanism, and the most honest name for that mechanism is a
uniform radical-ratio theorem.
