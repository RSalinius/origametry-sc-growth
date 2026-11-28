import SCGrowth.Lower
import SCGrowth.Upper
import SCGrowth.Analytic

/-!
# Resultado principal sobre el Open Problem 5.1

`|SC n|` es **superpolinomial** (`SC_superpoly`) y **subexponencial** (`SC_subexp`).
En particular, no crece exponencialmente.
-/

namespace SCGrowth

/-- **T2 (subexponencial).** Para todo `ε > 0`, `|SC n| ≤ (1+ε)^n` para `n` grande. -/
theorem SC_subexp (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ((SC n).card : ℝ) ≤ (1 + ε) ^ n := by
  obtain ⟨N, hN⟩ := eventually_sqrt_pow_le ε hε
  refine ⟨N, fun n hn => le_trans ?_ (hN n hn)⟩
  exact_mod_cast card_SC_le_sqrt n

/-- **Teorema principal.** `|SC n|` crece más rápido que cualquier polinomio y más
despacio que cualquier exponencial `(1+ε)^n`. -/
theorem SC_growth :
    (∀ d : ℕ, ∃ N, ∀ n ≥ N, n ^ d ≤ (SC n).card) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n ≥ N, ((SC n).card : ℝ) ≤ (1 + ε) ^ n) :=
  ⟨SC_superpoly, SC_subexp⟩

end SCGrowth
