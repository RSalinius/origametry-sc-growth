import SCGrowth.Partitions

/-!
# Comparación con la cota de Chang y Hull

Chang y Hull probaron `|SC n| ≤ (n+1) · 2^(n-2)` (manuscrito, 2011, Thm. 9).
Mostramos que la cota por particiones es estrictamente mejor para `n ≥ 3`:

  `|SC n| ≤ P(n) = Σ_{s<n} (n-s) p(s) ≤ 2^n - 1 < (n+1) · 2^(n-2)`.

Ingredientes: `p(s) ≤ 2^(s-1)` (toda partición proviene de una composición, y hay
`2^(s-1)` composiciones de `s`), y la identidad `Σ_{s<n} (n-s) 2^(s-1) + 1 = 2^n`.
-/

namespace SCGrowth

/-- `p(s) ≤ 2^(s-1)`, vía la sobreyección `Composition s → Nat.Partition s`. -/
theorem card_partition_le_pow (s : ℕ) : Fintype.card (Nat.Partition s) ≤ 2 ^ (s - 1) := by
  have h := Fintype.card_le_of_surjective (Nat.Partition.ofComposition s) Nat.Partition.ofComposition_surj
  rw [composition_card s] at h
  convert h

/-- `Σ_{s<n} (n-s) · 2^(s-1) + 1 = 2^n` para `n ≥ 1`. -/
theorem sum_weighted_pow (n : ℕ) (hn : 1 ≤ n) :
    (∑ s ∈ Finset.range n, (n - s) * 2 ^ (s - 1)) + 1 = 2 ^ n := by
  have geom : ∀ m : ℕ, ∑ s ∈ Finset.range (m + 1), 2 ^ (s - 1) = 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      simp [pow_succ]; ring
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h1 : ∑ s ∈ Finset.range (n + 1), (n + 1 - s) * 2 ^ (s - 1)
        = ∑ s ∈ Finset.range (n + 1), ((n - s) * 2 ^ (s - 1) + 2 ^ (s - 1)) := by
      apply Finset.sum_congr rfl
      intro s hs
      have : s ≤ n := by simpa [Nat.lt_succ_iff] using hs
      have : n + 1 - s = (n - s) + 1 := by omega
      rw [this]; ring
    rw [h1, Finset.sum_add_distrib, geom n, Finset.sum_range_succ]
    simp only [Nat.sub_self, zero_mul, add_zero]
    rw [pow_succ]
    omega

/-- `P(n) ≤ 2^n - 1` para `n ≥ 1`. -/
theorem partition_bound_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ s ∈ Finset.range n, (n - s) * Fintype.card (Nat.Partition s) ≤ 2 ^ n - 1 := by
  have h1 : ∑ s ∈ Finset.range n, (n - s) * Fintype.card (Nat.Partition s)
      ≤ ∑ s ∈ Finset.range n, (n - s) * 2 ^ (s - 1) :=
    Finset.sum_le_sum fun s _ => Nat.mul_le_mul_left _ (card_partition_le_pow s)
  have := sum_weighted_pow n hn
  omega

/-- `2^n - 1 < (n+1) · 2^(n-2)` para `n ≥ 3`. -/
theorem pow_sub_one_lt (n : ℕ) (hn : 3 ≤ n) : 2 ^ n - 1 < (n + 1) * 2 ^ (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  rw [pow_add]
  nlinarith [Nat.sub_add_cancel (show 1 ≤ 2 ^ k * 2 ^ 2 by norm_num; omega)]

/-- **Mejora estricta de la cota de Chang y Hull** para `n ≥ 3`. -/
theorem card_SC_lt_changHull (n : ℕ) (hn : 3 ≤ n) :
    (SC n).card < (n + 1) * 2 ^ (n - 2) := by
  have h1 := card_SC_le_partitions n
  have h2 := partition_bound_le n (by omega)
  have h3 := pow_sub_one_lt n hn
  omega

end SCGrowth
