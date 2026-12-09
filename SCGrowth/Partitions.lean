import SCGrowth.Defs

/-!
# Reducción a particiones ordinarias y cota superior por particiones

Identidad clave: `C(2m+2, m+1) = 2 · C(2m+1, m)`, es decir
`cfac false (m+1) = cfac false 1 * cfac true m` (pues `cfac false 1 = 2`).
Así, toda parte de color `false` y tamaño `≥ 2` puede sustituirse por una parte
`false` de tamaño 1 y una parte `true` de tamaño `m`, sin cambiar producto ni peso:

  `SC n = { top j * 2^r * ∏_{m ∈ S} cfac true m : j ≥ 1, j + r + Σ S = n }`.

Por tanto `|SC n| ≤ Σ_{s < n} (n - s) · p(s)`, con `p` el número de particiones.
-/

namespace SCGrowth

/-- `C(2m+2, m+1) = 2 · C(2m+1, m)`. -/
theorem cfac_false_succ (m : ℕ) : cfac false (m + 1) = 2 * cfac true m := by
  simp only [cfac, Bool.false_eq_true, ite_false, ite_true]
  have h1 : 2 * (m + 1) = (2 * m + 1) + 1 := by ring
  rw [h1, Nat.choose_succ_succ, Nat.choose_symm_half]
  ring

theorem aux_part : ∀ s : Multiset (Bool × ℕ), (∀ p ∈ s, 1 ≤ p.2) →
    ∃ (r : ℕ) (S : Multiset ℕ), (∀ m ∈ S, 1 ≤ m) ∧ r + S.sum = weight s ∧
      prodFac s = 2 ^ r * (S.map (cfac true)).prod := by
  intro s
  induction s using Multiset.induction_on with
  | empty => intro _; exact ⟨0, 0, by simp, by simp, by simp⟩
  | cons p s ih =>
    intro h
    obtain ⟨r, S, hS, hw, hp⟩ := ih (fun q hq => h q (Multiset.mem_cons_of_mem hq))
    have hp1 := h p (Multiset.mem_cons_self p s)
    obtain ⟨c, k⟩ := p
    simp only at hp1
    rw [weight_cons, prodFac_cons]
    cases c
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · refine ⟨r + 1, S, hS, ?_, ?_⟩
        · simp only; omega
        · simp only [cfac_false_succ, hp]
          have : cfac true 0 = 1 := by simp [cfac]
          rw [this]; ring
      · refine ⟨r + 1, m ::ₘ S, ?_, ?_, ?_⟩
        · intro x hx
          rcases Multiset.mem_cons.1 hx with rfl | hx
          · exact hm
          · exact hS x hx
        · simp only [Multiset.sum_cons]; omega
        · simp only [cfac_false_succ, hp, Multiset.map_cons, Multiset.prod_cons]; ring
    · refine ⟨r, k ::ₘ S, ?_, ?_, ?_⟩
      · intro x hx
        rcases Multiset.mem_cons.1 hx with rfl | hx
        · exact hp1
        · exact hS x hx
      · simp only [Multiset.sum_cons]; omega
      · simp only [hp, Multiset.map_cons, Multiset.prod_cons]; ring

/-- **R2 (reducción).** Caracterización de `SC n` con particiones ordinarias. -/
theorem mem_SC_iff_part {n x : ℕ} :
    x ∈ SC n ↔ ∃ (j r : ℕ) (S : Multiset ℕ),
      1 ≤ j ∧ (∀ m ∈ S, 1 ≤ m) ∧ j + r + S.sum = n ∧
      x = top j * 2 ^ r * (S.map (cfac true)).prod := by
  rw [mem_SC_iff]
  constructor
  · rintro ⟨j, s, hj, hs, hjs, rfl⟩
    obtain ⟨r, S, hS, hw, hp⟩ := aux_part s hs
    exact ⟨j, r, S, hj, hS, by omega, by rw [hp]; ring⟩
  · rintro ⟨j, r, S, hj, hS, hn, rfl⟩
    refine ⟨j, Multiset.replicate r (false, 1) + S.map (fun m => (true, m)), hj, ?_, ?_, ?_⟩
    · intro p hp
      rcases Multiset.mem_add.1 hp with h | h
      · rw [Multiset.eq_of_mem_replicate h]
      · obtain ⟨m, hm, rfl⟩ := Multiset.mem_map.1 h
        exact hS m hm
    · simp [weight, Multiset.map_add, Multiset.map_map, Function.comp_def]
      omega
    · have h2 : cfac false 1 = 2 := by decide
      simp [prodFac, Multiset.map_add, Multiset.map_map, Function.comp_def, h2]
      ring

/-- **R3 (cota por particiones).** `|SC n| ≤ Σ_{s<n} (n - s) · p(s)`. -/
theorem card_SC_le_partitions (n : ℕ) :
    (SC n).card ≤ ∑ s ∈ Finset.range n, (n - s) * Fintype.card (Nat.Partition s) := by
  classical
  let U : Finset (Σ s : ℕ, ℕ × Nat.Partition s) :=
    (Finset.range n).sigma (fun s => Finset.range (n - s) ×ˢ Finset.univ)
  let val : (Σ s : ℕ, ℕ × Nat.Partition s) → ℕ := fun t =>
    top (n - t.1 - t.2.1) * 2 ^ t.2.1 * (t.2.2.parts.map (cfac true)).prod
  have hsub : SC n ⊆ U.image val := by
    intro x hx
    obtain ⟨j, r, S, hj, hS, hn, rfl⟩ := mem_SC_iff_part.1 hx
    refine Finset.mem_image.2 ⟨⟨S.sum, (r, ⟨S, fun h => hS _ h, rfl⟩)⟩, ?_, ?_⟩
    · simp only [U, Finset.mem_sigma, Finset.mem_range, Finset.mem_product, Finset.mem_univ,
        and_true]
      omega
    · simp only [val]
      have : n - S.sum - r = j := by omega
      rw [this]
  calc (SC n).card ≤ (U.image val).card := Finset.card_le_card hsub
    _ ≤ U.card := Finset.card_image_le
    _ = _ := by
      simp [U, Finset.card_sigma, Finset.card_product]

end SCGrowth
