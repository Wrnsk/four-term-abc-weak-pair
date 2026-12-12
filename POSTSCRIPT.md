# Postscript: status after the December 2026 abc claims

Date: 2026-12-13.

## What happened

In December 2026 there were public claims of AI-assisted proofs of the
abc conjecture and related problems:

- On 7--8 December, Levent Alpöge (Anthropic) announced results on abc,
  Vojta, and several other problems, and released a set of Lean files
  containing theorem statements; the proofs were not included
  (`sorry`).  See the coverage in
  [New Scientist](https://www.newscientist.com/article/2603171-mathematician-reports-eight-career-defining-ai-assisted-solutions/)
  and
  [Scientific American](https://www.scientificamerican.com/article/anthropic-employee-claims-to-have-toppled-several-of-maths-most-famous-problems/).
- On 12 December, OpenAI posted preprints and Lean formalizations,
  including abc and the Riemann hypothesis, in `openai/math`.  These
  are also claims, not peer-reviewed results.

As of this date, **abc is not an accepted theorem**.  Lean checks a
formal statement and proof; it does not by itself check that the
formal statement matches the intended informal statement, nor does it
replace mathematical refereeing.  A posted proof is not an accepted
proof.

## What this means for the project

Nothing in the repository is retracted.  The project was a study of
weakened pair hypotheses and conditional `n`-term bounds, not a proof
of abc.

- PSM's unconditional `n=4` bound (Theorem 1.6, with the `(α,D)`
  parameter extension; not a new proof) is unaffected.
- The conditional `n=5` results remain conditional on `H1_2` and
  `H1_0_2`; abc does not change that.
- `H1_2` and `H1_0_2` are **upper** bounds on radicals
  (`rad(ab) <= C R^2`), while abc is a **lower** bound on
  `rad(abc)`.  A proof of abc would **not** settle them; see
  `notes/52_method_map.md` and `notes/55_status_and_next_project.md`.
  The conditional `n=5` theorem therefore does not become unconditional
  just because abc is proved.
- What abc **would** imply is the opposite-direction target
  `rad(2^a+3^b) >= H^{1-epsilon}` (Project R), not H1_2.
- `H1_poly`, Project R, and the negative results (H1_0_2 hunt,
  polynomial small-pair failure) are unaffected.

## Repository status

- Frozen at tag `v1.8.0` (paper unchanged since `v1.7.0`).
- Lean: 6743 jobs, no `sorry`, one axiom (`theorem_2_2`).
- PDFs: `paper/main.pdf` (9 pages), `paper/formalization_note.pdf`
  (3 pages), `paper/project_R_report.pdf` (3 pages).

## If abc is verified

`H1_2` and `H1_0_2` do **not** follow from abc: they are upper bounds
on radicals, abc gives lower bounds.  If abc is verified, the natural
consequences are:

1. the Project R target `rad(2^a+3^b) >= H^{1-epsilon}`;
2. possibly a different route to `n=5`, but not the H1_2-based one;
3. no automatic removal of H1_2/H1_0_2 from the current conditional
   theorem.

Until then, the honest status is: **conditional results, unverified
external claims, project frozen.**
