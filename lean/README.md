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

The project compiles: `lake build` succeeds (6625 jobs) with Lean
4.37.0-rc1 and the Mathlib revision pinned in `lake-manifest.json`.
The lemma `isCoprime_add_add_of_sum_zero` is the first formalization step.

If we formalize the reduction of note 04, Theorem 2.2 of
Pasten–Sepúlveda-Manso will be taken as an **axiom** (or a named
hypothesis), clearly marked as such, since formalizing its proof is out of
scope. The reduction itself (Step 1 of note 04) is elementary.

## Roadmap

- [x] Coprimality lemma from note 04, Step 1.
- [ ] Step-1 reduction (combinatorial): plan in
      `../notes/10_lean_reduction_plan.md`.
- [ ] Definitions of `rad`, `log_k^*` (from note 01).
- [ ] The full weakened pair lemma (note 04, Lemma 1) — depends on
      Theorem 2.2 of Pasten–Sepúlveda-Manso, which will be axiomatized
      (and clearly marked as an axiom) rather than formalized.