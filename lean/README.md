# Lean formalization

This directory contains Lean 4 + Mathlib formalization of results in
`../notes/`.

## Setup

Install `elan` (the Lean version manager) from
https://leanprover-community.github.io/get_started.html. Then run:

    lake build

The first build downloads Mathlib (~30 minutes, ~5 GB). Subsequent
builds are fast.

## Current contents

- `FourTermABC/Basic.lean` — the coprimality lemma from Step 1 of
  note 04: if `x₁ + x₂ + x₃ + x₄ = 0` and `IsCoprime x₃ x₄`, then
  `IsCoprime (x₁ + x₂) x₃` and `IsCoprime (x₁ + x₂) x₄`.
- `FourTermABC/Reduction.lean` — the **Step-1 reduction** of note 04
  (`FourTermABC.exists_triple`): an admissible quadruple with a small pair
  sum produces `a b c : ℕ` with `0 < a, b, c`, `a + b = c = H`,
  `a = |x₁ + x₂|`, pairwise coprime, and `b * c ∣ product`.  The case split
  `H = |x₁|, |x₂|, |x₃|, |x₄|`, the sign analysis (`y ≠ 0`, opposite signs),
  and the divisibility are all proved; no `sorry`.
- `FourTermABC/Radical.lean` — the squarefree kernel `rad` (via Mathlib's
  `UniqueFactorizationMonoid.radical`) and the strengthened Step-1 theorem
  `FourTermABC.exists_triple_rad`, which additionally gives
  `rad (b * c) ∣ rad (x₁ x₂ x₃ x₄)` — the note's `R' | R`.
- `FourTermABC/LogStar.lean` — the truncated iterated logarithm
  `logStar k t = max (log_k t, 1)` (with the paper's truncation convention),
  plus basic lemmas: `1 ≤ logStar`, positivity, unfolding for
  `k = 0,1,2,3`, and `logStar (k+1) t = Real.log (logStar k t)` when the
  relevant iterates are `≥ 1`.

## Status

The project compiles: `lake build` succeeds (6633 jobs) with Lean
4.37.0-rc1 and the Mathlib revision pinned in `lake-manifest.json`.

The reduction, the `R' | R` interface, and `log_k^*` are formalized.  The
analytic chain (Steps 3–5 of note 04) and Theorem 2.2 are not formalized.

The project uses Lean's `module` system: declarations are private by
default, and the public API is marked `public` (with `public import`), so
downstream files can use the lemmas.

## Roadmap

- [x] Coprimality lemma from note 04, Step 1.
- [x] Step-1 reduction (combinatorial): `FourTermABC/Reduction.lean`;
      plan in `../notes/10_lean_reduction_plan.md`.
- [x] Definition of `rad` and the `R' | R` interface:
      `FourTermABC/Radical.lean`.
- [x] Definition of `log_k^*` and basic truncation lemmas:
      `FourTermABC/LogStar.lean`.
- [ ] Analytic chain (Steps 3–5 of note 04): absorption of iterated logs;
      plan in `../notes/11_lean_analytic_plan.md`.
- [ ] Theorem 2.2 of Pasten–Sepúlveda-Manso as a clearly marked axiom,
      followed by the full Lemma 1.