import SCGrowth.Injective

/-!
# L5 y T1: cota inferior superpolinomial para `|SC n|`

* L5: si `S` es un multiconjunto de primos impares con `Σ_{p∈S} (p-1)/2 + 1 = n`,
  entonces `2 * bprod S ∈ SC n` (tomando `j = 1` y color `true` en `mem_SC_iff`).
  Con `bprod_injective`, toda familia de tales `S` tiene cardinal `≤ |SC n|`.
* Familia explícita: `D` primos distintos `q i ≥ 5` con exponentes `k i < K`, y el resto
  del peso se rellena con copias de `3` (peso `(3-1)/2 = 1`). Da `K ^ D ≤ |SC n|`.
* T1: para todo `d`, `n ^ d ≤ |SC n|` para `n` grande (se toma `D = d + 1`).
-/

namespace SCGrowth

/-- Peso de un multiconjunto de primos: `Σ (p-1)/2`. -/
def pweight (S : Multiset ℕ) : ℕ := (S.map fun p => (p - 1) / 2).sum

theorem pweight_add (A B : Multiset ℕ) : pweight (A + B) = pweight A + pweight B := by
  simp [pweight]

theorem pweight_replicate (k a : ℕ) : pweight (Multiset.replicate k a) = k * ((a - 1) / 2) := by
  simp [pweight, Multiset.map_replicate]

theorem pweight_sum {ι : Type*} (s : Finset ι) (f : ι → Multiset ℕ) :
    pweight (∑ i ∈ s, f i) = ∑ i ∈ s, pweight (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pweight]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, pweight_add, ih]

/-- **L5.** -/
theorem two_mul_bprod_mem_SC {n : ℕ} {S : Multiset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (hw : pweight S + 1 = n) :
    2 * bprod S ∈ SC n := by
  refine (mem_SC_iff).2 ⟨1, S.map (fun p => (true, (p - 1) / 2)), le_rfl, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hp
    have h1 := (hS a ha).1.two_le
    have h2 := (hS a ha).2
    simp only
    omega
  · unfold pweight at hw
    simp [weight, Multiset.map_map, Function.comp_def]
    omega
  · have : prodFac (S.map (fun p => (true, (p - 1) / 2))) = bprod S := by
      unfold prodFac bprod
      rw [Multiset.map_map]
      congr 1
      apply Multiset.map_congr rfl
      intro a ha
      have h1 := (hS a ha).1.two_le
      have h2 := (hS a ha).2
      have : a % 2 = 1 := by
        rcases (hS a ha).1.eq_two_or_odd with h | h
        · exact absurd h h2
        · exact h
      simp only [Function.comp]
      exact (choose_half_eq_cfac this).symm
    rw [this]
    simp [top]

/-- **L5 (conteo).** Toda familia finita de multiconjuntos admisibles tiene cardinal
`≤ |SC n|`. -/
theorem card_le_card_SC {n : ℕ} (F : Finset (Multiset ℕ))
    (hF : ∀ S ∈ F, (∀ p ∈ S, p.Prime ∧ p ≠ 2) ∧ pweight S + 1 = n) :
    F.card ≤ (SC n).card := by
  apply Finset.card_le_card_of_injOn (fun S => 2 * bprod S)
  · intro S hS
    exact two_mul_bprod_mem_SC (hF S hS).1 (hF S hS).2
  · intro S hS T hT h
    have h' : bprod S = bprod T := by simpa using h
    exact bprod_injective (hF S hS).1 (hF T hT).1 h'

/-- Familia explícita: `K ^ D ≤ |SC n|` si hay `D` primos distintos `≥ 5` y
`K · Σ (q i - 1)/2 + 1 ≤ n`. -/
theorem pow_le_card_SC {D : ℕ} (q : Fin D → ℕ) (hq : ∀ i, (q i).Prime ∧ 5 ≤ q i)
    (hinj : Function.Injective q) {K n : ℕ}
    (hK : K * (∑ i, (q i - 1) / 2) + 1 ≤ n) :
    K ^ D ≤ (SC n).card := by
  classical
  let fam : (Fin D → ℕ) → Multiset ℕ := fun k =>
    (∑ i, Multiset.replicate (k i) (q i)) +
      Multiset.replicate (n - 1 - ∑ i, k i * ((q i - 1) / 2)) 3
  have hcount : ∀ k j, (fam k).count (q j) = k j := by
    intro k j
    have h3 : q j ≠ 3 := by have := (hq j).2; omega
    simp only [fam, Multiset.count_add, Multiset.count_sum', Multiset.count_replicate]
    have : ∀ i, (if q i = q j then k i else 0) = if i = j then k i else 0 := by
      intro i
      by_cases h : i = j
      · subst h; simp
      · have : q i ≠ q j := fun e => h (hinj e)
        simp [this, h]
    simp [this, h3, Ne.symm h3, hinj.eq_iff]
  have hfinj : Function.Injective fam := by
    intro k l h
    funext j
    rw [← hcount k j, ← hcount l j, h]
  have hsum : ∀ k : Fin D → ℕ, (∀ i, k i < K) →
      ∑ i, k i * ((q i - 1) / 2) ≤ K * (∑ i, (q i - 1) / 2) := by
    intro k hk
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    exact Nat.mul_le_mul_right _ (hk i).le
  have key := card_le_card_SC (n := n) ((Fintype.piFinset fun _ : Fin D => Finset.range K).image fam) ?_
  · rw [Finset.card_image_of_injective _ hfinj, Fintype.card_piFinset] at key
    simpa using key
  · intro S hS
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hS
    have hk' : ∀ i, k i < K := fun i => by simpa using (Fintype.mem_piFinset.1 hk i)
    have hle := hsum k hk'
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases Multiset.mem_add.1 hp with hp | hp
      · obtain ⟨i, -, hi⟩ := Multiset.mem_sum.1 hp
        rw [Multiset.eq_of_mem_replicate hi]
        exact ⟨(hq i).1, by have := (hq i).2; omega⟩
      · rw [Multiset.eq_of_mem_replicate hp]
        exact ⟨Nat.prime_three, by norm_num⟩
    · simp only [fam, pweight_add, pweight_sum, pweight_replicate]
      omega

/-- **T1 (superpolinomial).** Para todo `d`, `n ^ d ≤ |SC n|` para `n` suficientemente
grande. -/
theorem SC_superpoly (d : ℕ) : ∃ N, ∀ n ≥ N, n ^ d ≤ (SC n).card := by
  let q : Fin (d + 1) → ℕ := fun i => Nat.nth Nat.Prime (i.1 + 2)
  have hq5 : ∀ i, 5 ≤ q i := by
    intro i
    have := Nat.nth_monotone Nat.infinite_setOfPred_prime (show 2 ≤ i.1 + 2 by omega)
    rw [Nat.nth_prime_two_eq_five] at this
    exact this
  have hq : ∀ i, (q i).Prime ∧ 5 ≤ q i := fun i => ⟨Nat.prime_nth_prime _, hq5 i⟩
  have hinj : Function.Injective q := by
    intro i j h
    have := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective h
    exact Fin.ext (by simpa using this)
  set Hs := ∑ i, (q i - 1) / 2 with hHs
  have hHs1 : 1 ≤ Hs := by
    have : (q 0 - 1) / 2 ≤ Hs :=
      Finset.single_le_sum (f := fun i => (q i - 1) / 2) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ 0)
    have := hq5 0
    omega
  refine ⟨Hs * ((2 * Hs) ^ d + 1) + 1, fun n hn => ?_⟩
  set K := (n - 1) / Hs with hKdef
  have hK1 : K * Hs ≤ n - 1 := Nat.div_mul_le_self _ _
  have hKlow : (2 * Hs) ^ d + 1 ≤ K := by
    rw [hKdef, Nat.le_div_iff_mul_le (by omega), mul_comm]
    omega
  have hup : n ≤ Hs * (K + 1) := by
    have h1 := Nat.div_add_mod (n - 1) Hs
    have h2 := Nat.mod_lt (n - 1) (show Hs > 0 by omega)
    rw [← hKdef] at h1
    rw [mul_add]
    omega
  have hcard := pow_le_card_SC q hq hinj (K := K) (n := n) (by rw [← hHs]; omega)
  refine le_trans ?_ hcard
  have hn2 : n ≤ 2 * Hs * K := by
    have : 1 ≤ K := by
      have := Nat.one_le_pow d (2 * Hs) (by omega)
      omega
    nlinarith
  calc n ^ d ≤ (2 * Hs * K) ^ d := Nat.pow_le_pow_left hn2 d
    _ = (2 * Hs) ^ d * K ^ d := by rw [mul_pow]
    _ ≤ K * K ^ d := Nat.mul_le_mul_right _ (by omega)
    _ = K ^ (d + 1) := by rw [pow_succ]; ring

end SCGrowth
