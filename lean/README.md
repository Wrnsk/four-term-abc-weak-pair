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

## Status

The lemma `isCoprime_add_add_of_sum_zero` is the first formalization
step. It is expected to compile with recent Mathlib (v4.13.0 or later);
if it does not, the `linear_combination` step may need adjustment
(e.g., replacing it with `ring_nf` or `nlinarith`). If you encounter
errors, report them in the repository issues.

## Roadmap

- [x] Coprimality lemma from note 04, Step 1.
- [ ] Definitions of `rad`, `log_k^*` (from note 01).
- [ ] The full weakened pair lemma (note 04, Lemma 1) — depends on
      Theorem 2.2 of Pasten–Sepúlveda-Manso, which would need to be
      axiomatized or formalized separately.