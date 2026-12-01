module

public import FourTermABC.LogStar
public import FourTermABC.Radical
import Mathlib.Tactic

/-!
  Theorem22.lean

  Theorem 2.2 of Pasten--Sepúlveda-Manso, *On the abc and the abcd
  conjectures* (arXiv:2406.05083), taken as an **axiom**.

  This is the only unproved mathematical input in the Lean development.
  The statement is equation (2.1) of the paper: for pairwise coprime
  positive integers `a, b, c` with `a + b = c`,

      log(c/a) / log_2^*(c)  ≤
        exp( κ · (log_3^*(rad(bc)) / log_2^*(rad(bc))) · log(rad(bc)) ).

  The constant `κ > 0` is existential and absolute.  We do **not** prove
  Theorem 2.2 here: the paper derives it from Matveev's theorem on linear
  forms in logarithms (Lemma 2.1 of the paper).  See
  `notes/16_theorem_2_2_feasibility.md` for the proof sketch, what a Lean
  proof would require, and the realistic three-level scope.
-/

namespace FourTermABC

/-- **Axiom (Theorem 2.2 of Pasten–Sepúlveda-Manso).**  There is an
absolute constant `κ > 0` such that for all pairwise coprime positive
integers `a, b, c` with `a + b = c`,
`log(c/a) / log_2^*(c) ≤ exp(κ · (log_3^* rad(bc) / log_2^* rad(bc)) ·
log rad(bc))`. -/
public axiom theorem_2_2 :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ a b c : ℕ, 0 < a → 0 < b → 0 < c →
        Nat.Coprime a b → Nat.Coprime a c → Nat.Coprime b c →
        a + b = c →
        Real.log ((c : ℝ) / (a : ℝ)) / logStar 2 (c : ℝ) ≤
          Real.exp
            (κ * (logStar 3 ((rad ((b * c : ℕ) : ℤ)) : ℝ) /
                  logStar 2 ((rad ((b * c : ℕ) : ℤ)) : ℝ)) *
             Real.log ((rad ((b * c : ℕ) : ℤ)) : ℝ))

end FourTermABC
