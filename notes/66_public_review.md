# Public review: where to post and what to say

Date: 2026-12-13.  Status: draft, not posted.

## Venue caveats

- `r/math` is hostile to AI-generated mathematics and to
  self-promotion; a post may be removed.  If posting there, disclose
  AI assistance in the first line and do not claim abc.
- `r/LeanMath` / Lean Zulip (`#mathlib`, `#general`) are better for
  the formalization part: the artifact is concrete and checkable.
- MathOverflow is **not** for "please review my proof"; a question
  must be a specific mathematical question.
- Do not post to arXiv without endorsement/referee; the paper is a
  draft and `n=4` is PSM.

Recommendation: ask on Lean Zulip first.  Reddit only if the goal is
visibility, not verification.

## Draft post

Title: A frozen conditional `n=5` abc-type reduction with Lean — looking
for harsh critique, not a proof of abc

Body:

> **AI disclosure:** this repository was built with extensive AI
> assistance; see `AI_DISCLOSURE.md`.  I am looking for concrete
> errors, not encouragement.
>
> I froze a small research repository and would like specific
> criticism.  It is **not** a proof of abc, and it is **not**
> peer-reviewed.
>
> What it contains:
>
> - `n=4`: PSM's Theorem 1.6 bound, formalized in a generalized
>   `(alpha,D)` form.  The theorem is PSM's, not mine.
> - `n=5`: a conditional reduction.  `H`-off reduces to the upper-bound
>   radical estimate `H1_2`; `z=0` reduces to `H1_0_2`; `H`-on-pair is
>   linear.  `H1_2` and `H1_0_2` are open and may be false.
> - Lean: 6743 jobs, no `sorry`, one axiom (`theorem_2_2`).
> - A data report on the squarefull part of `2^a+3^b` (Project R);
>   empirical only.
>
> What I am **not** claiming: abc, unconditional `n=5`, or that abc
> implies `H1_2`.  abc is a lower bound on `rad(abc)`; `H1_2` is an
> upper bound on `rad(ab)`, so abc would give the opposite-direction
> Project R bound, not `H1_2`.
>
> Specific questions: is the `(alpha,D)` generalization correct?  Is
> the divided triple in `N5HOff.lean` correct?  Are `H1_2/H1_0_2`
> really open, and is there a known counterexample family?  Is the
> `H1_poly` observation (`F(CR^A) <= C_A F(R)`) correct?
>
> Repo: https://github.com/Wrnsk/four-term-abc-weak-pair
> Review guide: `CRITIQUE.md`

## What to do with feedback

- File concrete corrections as GitHub issues or notes, not immediate
  edits; the repo is frozen, so changes should be versioned.
- If a reviewer finds a real error in a paper claim, fix the paper and
  add a note; do not silently edit.
- General "abc is hard" remarks are not actionable; ignore them.
