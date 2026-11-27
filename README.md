# four-term-abc-weak-pair

Research notes on a **weakened pair condition** for the four-term abc conjecture (abcd).

## What is this?

Pasten and Sepúlveda-Manso (arXiv:2406.05083) proved the first unconditional
subexponential bound towards the abcd conjecture, under the hypothesis that the
minimal pair sum among `x_1, ..., x_4` is small:

    min_{i<j} |x_i + x_j|  ≤  H / exp( (log H)^τ · log_2^* H ).    (original)

This repository records a **weakening** of that hypothesis: the factor `log_2^* H`
in the denominator can be replaced by `√(log_2^* H)` (and, by the same argument,
by `(log_2^* H)^α` for any fixed `α ∈ (0, 1]`), at the cost of a larger constant
in the final bound. The class of quadruples to which the bound applies is
strictly enlarged; the asymptotic shape of the bound is unchanged.

## Status

- **Notes only.** No peer-reviewed publication, no Lean formalization yet.
- **Main result:** `notes/04_four_term_weakened.md` (Lemma 1).
- **Review:** the proof has been independently reviewed by two AI agents and
  found sound; the only recurring remark — continuity of `F` at the truncation
  points of `log_k^*` — is now resolved in §1 via the equivalent form
  `log_k^* = max(log_k, 1)`.

## Repository structure

    notes/
      01_setup.md                 -- definitions and conventions
      04_four_term_weakened.md    -- main lemma
    README.md
    AI_DISCLOSURE.md
    LICENSE                         (MIT, for code)
    LICENSE-CC-BY-4.0               (for text)

## AI disclosure

See `AI_DISCLOSURE.md`. In short: AI (DeepSeek) was used as an auxiliary tool
for structuring, checking algebraic manipulations, and drafting routine
lemmas. All key mathematical steps and conclusions are reviewed by the human
author, who takes responsibility for the content.

## License

- Textual content (notes, proofs, documentation): **CC BY 4.0**
  (see `LICENSE-CC-BY-4.0`).
- Code (current and future, including Lean): **MIT** (see `LICENSE`).

## Reference

    H. Pasten, R. Sepúlveda-Manso,
    "On the abc and the abcd conjectures", arXiv:2406.05083.

## Contributing

Comments, corrections, and counterexamples are welcome via GitHub issues.
Please do not submit AI-generated "proofs" without independent verification.
