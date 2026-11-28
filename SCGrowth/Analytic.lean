import Mathlib

/-!
# U3: `(2n+3)^(3√n+4)` es subexponencial

Lema analítico puro, independiente de origami.
-/

namespace SCGrowth

/-- **U3.** Para todo `ε > 0`, `(2n+3)^(3⌊√n⌋+4) ≤ (1+ε)^n` para `n` grande. -/
theorem eventually_sqrt_pow_le (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ((2 * n + 3 : ℕ) : ℝ) ^ (3 * Nat.sqrt n + 4) ≤ (1 + ε) ^ n := by
  have hc : 0 < Real.log (1 + ε) := Real.log_pos (by linarith)
  set c := Real.log (1 + ε) with hcdef
  refine ⟨⌈(56 / c) ^ 4⌉₊ + 1, fun n hn => ?_⟩
  have hn1 : (⌈(56 / c) ^ 4⌉₊ : ℝ) + 1 ≤ n := by exact_mod_cast hn
  have hceil := Nat.le_ceil ((56 / c) ^ 4)
  have hnR : (56 / c) ^ 4 ≤ (n : ℝ) := by linarith
  have hn0 : (1 : ℝ) ≤ n := by
    have : (0:ℝ) ≤ ⌈(56 / c) ^ 4⌉₊ := Nat.cast_nonneg _
    linarith
  set s := Real.sqrt (Real.sqrt n) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = Real.sqrt n := Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs4 : s ^ 4 = n := by
    have : s ^ 4 = (s ^ 2) ^ 2 := by ring
    rw [this, hs2, Real.sq_sqrt (Nat.cast_nonneg _)]
  have hs1 : 1 ≤ s := by
    by_contra h
    push Not at h
    have : s ^ 4 < 1 := pow_lt_one₀ hs0 h (by norm_num)
    linarith
  have hsc : 56 / c ≤ s := by
    by_contra h
    push Not at h
    have : s ^ 4 < (56 / c) ^ 4 := by
      apply pow_lt_pow_left₀ h hs0 (by norm_num)
    linarith
  have hk : (Nat.sqrt n : ℝ) ≤ s ^ 2 := by rw [hs2]; exact Real.nat_sqrt_le_real_sqrt
  have hx : ((2 * n + 3 : ℕ) : ℝ) ≤ 16 * s ^ 4 := by
    push_cast; rw [hs4]; linarith
  have hxpos : (0:ℝ) < ((2 * n + 3 : ℕ) : ℝ) := by positivity
  have hlog : Real.log ((2 * n + 3 : ℕ) : ℝ) ≤ 8 * s := by
    calc Real.log ((2 * n + 3 : ℕ) : ℝ) ≤ Real.log (2 * s) ^ 0 * 0 + Real.log (16 * s ^ 4) :=
          by simpa using Real.log_le_log hxpos hx
      _ = 4 * Real.log (2 * s) := by
          have : (16 * s ^ 4 : ℝ) = (2 * s) ^ 4 := by ring
          rw [this, Real.log_pow]; simp
      _ ≤ 4 * (2 * s - 1) := by
          have := Real.log_le_sub_one_of_pos (x := 2 * s) (by positivity)
          linarith
      _ ≤ 8 * s := by linarith
  have hlogpos : 0 ≤ Real.log ((2 * n + 3 : ℕ) : ℝ) :=
    Real.log_nonneg (by push_cast; linarith)
  have hmain : ((3 * Nat.sqrt n + 4 : ℕ) : ℝ) * Real.log ((2 * n + 3 : ℕ) : ℝ) ≤ n * c := by
    have h1 : ((3 * Nat.sqrt n + 4 : ℕ) : ℝ) ≤ 7 * s ^ 2 := by
      push_cast; nlinarith
    have h2 : ((3 * Nat.sqrt n + 4 : ℕ) : ℝ) * Real.log ((2 * n + 3 : ℕ) : ℝ)
        ≤ 7 * s ^ 2 * (8 * s) :=
      mul_le_mul h1 hlog hlogpos (by positivity)
    have h3 : 56 ≤ c * s := by
      have := mul_le_mul_of_nonneg_left hsc hc.le
      rwa [mul_div_cancel₀ _ hc.ne'] at this
    rw [← hs4]
    nlinarith [pow_pos (by linarith : (0:ℝ) < s) 3]
  have hpos : (0:ℝ) < (((2 * n + 3 : ℕ) : ℝ)) ^ (3 * Nat.sqrt n + 4) := by positivity
  rw [← Real.log_le_log_iff hpos (by positivity), Real.log_pow, Real.log_pow]
  linarith

end SCGrowth
