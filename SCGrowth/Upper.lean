import SCGrowth.Defs

/-!
# U1, U2: cota superior combinatoria para `|SC n|`

Por `mem_SC_iff`, todo `x ∈ SC n` es `top j * prodFac s` con `j ≤ n` y `weight s ≤ n`
(partes `≥ 1`). Partimos `s` en partes pequeñas (tamaño `< K`) y grandes (`≥ K`):
* pequeñas: multiconjunto sobre `Bool × {0,…,K-1}` con multiplicidades `≤ n`
  → a lo sumo `(n+1)^(2K)` posibilidades;
* grandes: a lo sumo `n / K` partes, cada una en `Bool × {0,…,n}`
  → a lo sumo `(2n+3)^(n/K)` posibilidades (relleno con `none`).
-/

namespace SCGrowth

theorem weight_add (s t : Multiset (Bool × ℕ)) : weight (s + t) = weight s + weight t := by
  simp [weight]

theorem prodFac_add (s t : Multiset (Bool × ℕ)) : prodFac (s + t) = prodFac s * prodFac t := by
  simp [prodFac]

theorem mul_card_le_weight (m : ℕ) (s : Multiset (Bool × ℕ)) (h : ∀ p ∈ s, m ≤ p.2) :
    m * Multiset.card s ≤ weight s := by
  have := Multiset.card_nsmul_le_sum (s := s.map Prod.snd) (a := m)
    (by intro x hx; obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.1 hx; exact h p hp)
  simpa [weight, mul_comm] using this

/-- Multiconjuntos de cardinal `≤ L` con partes `≤ n`. -/
def Bset (n : ℕ) : ℕ → Finset (Multiset (Bool × ℕ))
  | 0 => {0}
  | L + 1 => ((Bset n L) ×ˢ (Finset.univ : Finset (Option (Bool × Fin (n + 1))))).image
      (fun t => match t.2 with
        | none => t.1
        | some p => (p.1, p.2.1) ::ₘ t.1)

theorem card_Bset (n L : ℕ) : (Bset n L).card ≤ (2 * n + 3) ^ L := by
  induction L with
  | zero => simp [Bset]
  | succ L ih =>
    calc (Bset n (L+1)).card ≤ ((Bset n L) ×ˢ
          (Finset.univ : Finset (Option (Bool × Fin (n + 1))))).card := Finset.card_image_le
      _ = (Bset n L).card * (2 * n + 3) := by
          rw [Finset.card_product]
          simp only [Finset.card_univ, Fintype.card_option, Fintype.card_prod, Fintype.card_bool,
            Fintype.card_fin]
          congr 1
      _ ≤ (2 * n + 3) ^ L * (2 * n + 3) := Nat.mul_le_mul_right _ ih
      _ = (2 * n + 3) ^ (L+1) := (pow_succ _ _).symm

theorem mem_Bset (n : ℕ) : ∀ (L : ℕ) (b : Multiset (Bool × ℕ)),
    Multiset.card b ≤ L → (∀ p ∈ b, p.2 ≤ n) → b ∈ Bset n L := by
  intro L
  induction L with
  | zero =>
    intro b hb _
    simp [Bset]; simpa using hb
  | succ L ih =>
    intro b hb hn
    by_cases h0 : b = 0
    · subst h0
      have := ih 0 (by simp) (by simp)
      simp only [Bset, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
        Prod.exists]
      exact ⟨0, none, this, rfl⟩
    · obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero h0
      obtain ⟨b', rfl⟩ := Multiset.exists_cons_of_mem hp
      have hb' : Multiset.card b' ≤ L := by simpa using hb
      have := ih b' hb' (fun q hq => hn q (Multiset.mem_cons_of_mem hq))
      have hp2 : p.2 < n + 1 := Nat.lt_succ_of_le (hn p (Multiset.mem_cons_self _ _))
      simp only [Bset, Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true,
        Prod.exists]
      exact ⟨b', some (p.1, ⟨p.2, hp2⟩), this, rfl⟩

/-- Codificación de multiconjuntos de partes pequeñas. -/
def enc (n K : ℕ) (f : Bool × Fin K → Fin (n + 1)) : Multiset (Bool × ℕ) :=
  ∑ p : Bool × Fin K, Multiset.replicate (f p) (p.1, p.2.1)

def Aset (n K : ℕ) : Finset (Multiset (Bool × ℕ)) :=
  (Finset.univ : Finset (Bool × Fin K → Fin (n + 1))).image (enc n K)

theorem card_Aset (n K : ℕ) : (Aset n K).card ≤ (n + 1) ^ (2 * K) := by
  calc (Aset n K).card ≤ (Finset.univ : Finset (Bool × Fin K → Fin (n + 1))).card :=
        Finset.card_image_le
    _ = (n + 1) ^ (2 * K) := by
        simp [Fintype.card_fun, Fintype.card_prod, Fintype.card_bool, mul_comm]

theorem mem_Aset (n K : ℕ) (a : Multiset (Bool × ℕ)) (hc : Multiset.card a ≤ n)
    (hK : ∀ p ∈ a, p.2 < K) : a ∈ Aset n K := by
  have hlt : ∀ p : Bool × Fin K, Multiset.count (p.1, p.2.1) a < n + 1 := fun p =>
    Nat.lt_succ_of_le ((Multiset.count_le_card _ _).trans hc)
  simp only [Aset, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun p => ⟨Multiset.count (p.1, p.2.1) a, hlt p⟩, ?_⟩
  ext q
  simp only [enc, Multiset.count_sum', Multiset.count_replicate]
  by_cases hq : q.2 < K
  · rw [Finset.sum_eq_single (q.1, ⟨q.2, hq⟩)]
    · simp
    · intro p _ hp
      rw [if_neg]
      intro h
      apply hp
      obtain ⟨c, m⟩ := p
      obtain ⟨c', m'⟩ := q
      simp only [Prod.mk.injEq] at h ⊢
      refine ⟨h.1, ?_⟩
      exact Fin.ext (by simpa using h.2)
    · simp
  · rw [Multiset.count_eq_zero.2 (fun h => hq (hK q h))]
    apply Finset.sum_eq_zero
    intro p _
    rw [if_neg]
    intro h
    apply hq
    rw [← h]; exact p.2.2

/-- **U1.** Cota de conteo con umbral `K`. -/
theorem card_SC_le (n K : ℕ) (hK : 1 ≤ K) :
    (SC n).card ≤ (n + 1) * (n + 1) ^ (2 * K) * (2 * n + 3) ^ (n / K) := by
  have hsub : SC n ⊆ ((Finset.range (n + 1)) ×ˢ (Aset n K ×ˢ Bset n (n / K))).image
      (fun t => top t.1 * prodFac t.2.1 * prodFac t.2.2) := by
    intro x hx
    obtain ⟨j, s, hj, hs, hjs, rfl⟩ := mem_SC_iff.1 hx
    have hsplit := Multiset.filter_add_not (fun p : Bool × ℕ => p.2 < K) s
    set a := s.filter (fun p : Bool × ℕ => p.2 < K) with ha
    set b := s.filter (fun p : Bool × ℕ => ¬ p.2 < K) with hb
    have hw : weight a + weight b = weight s := by rw [← weight_add, hsplit]
    have hpa : ∀ p ∈ a, 1 ≤ p.2 := fun p hp => hs p (Multiset.mem_of_mem_filter hp)
    have hpb : ∀ p ∈ b, K ≤ p.2 := fun p hp => by
      have := (Multiset.mem_filter.1 hp).2; omega
    have h1 := mul_card_le_weight 1 a hpa
    have h2 := mul_card_le_weight K b hpb
    have hwa : ∀ p ∈ a, p.2 ≤ n := fun p hp => by
      have : p.2 ≤ weight s := by
        have := Multiset.single_le_sum (s := s.map Prod.snd) (fun x _ => Nat.zero_le x) p.2
          (Multiset.mem_map_of_mem _ (Multiset.mem_of_mem_filter hp))
        simpa [weight] using this
      omega
    have hwb : ∀ p ∈ b, p.2 ≤ n := fun p hp => by
      have : p.2 ≤ weight s := by
        have := Multiset.single_le_sum (s := s.map Prod.snd) (fun x _ => Nat.zero_le x) p.2
          (Multiset.mem_map_of_mem _ (Multiset.mem_of_mem_filter hp))
        simpa [weight] using this
      omega
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, Prod.exists]
    refine ⟨j, a, b, ⟨by omega, mem_Aset n K a (by omega)
      (fun p hp => (Multiset.mem_filter.1 hp).2), mem_Bset n (n / K) b ?_ hwb⟩, ?_⟩
    · rw [Nat.le_div_iff_mul_le (by omega), mul_comm]; omega
    · rw [mul_assoc, ← prodFac_add, hsplit]
  calc (SC n).card ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ = (n + 1) * ((Aset n K).card * (Bset n (n / K)).card) := by
        rw [Finset.card_product, Finset.card_product, Finset.card_range]
    _ ≤ (n + 1) * ((n + 1) ^ (2 * K) * (2 * n + 3) ^ (n / K)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (card_Aset n K) (card_Bset n _))
    _ = _ := by ring

/-- **U2.** Con `K = √n + 1`. -/
theorem card_SC_le_sqrt (n : ℕ) :
    (SC n).card ≤ (2 * n + 3) ^ (3 * Nat.sqrt n + 4) := by
  have h := card_SC_le n (Nat.sqrt n + 1) (by omega)
  have hd : n / (Nat.sqrt n + 1) ≤ Nat.sqrt n := by
    have := Nat.lt_succ_sqrt n
    have : n / (Nat.sqrt n + 1) < Nat.sqrt n + 1 :=
      (Nat.div_lt_iff_lt_mul (by omega)).2 (by simpa using this)
    omega
  have hb : 1 ≤ 2 * n + 3 := by omega
  have e1 : (n + 1) ≤ (2 * n + 3) ^ 1 := by simp; omega
  have e2 : (n + 1) ^ (2 * (Nat.sqrt n + 1)) ≤ (2 * n + 3) ^ (2 * (Nat.sqrt n + 1)) :=
    Nat.pow_le_pow_left (by omega) _
  have e3 : (2 * n + 3) ^ (n / (Nat.sqrt n + 1)) ≤ (2 * n + 3) ^ (Nat.sqrt n) :=
    Nat.pow_le_pow_right (by omega) hd
  calc (SC n).card ≤ _ := h
    _ ≤ (2 * n + 3) ^ 1 * (2 * n + 3) ^ (2 * (Nat.sqrt n + 1)) * (2 * n + 3) ^ (Nat.sqrt n) :=
        Nat.mul_le_mul (Nat.mul_le_mul e1 e2) e3
    _ = (2 * n + 3) ^ (1 + 2 * (Nat.sqrt n + 1) + Nat.sqrt n) := by rw [pow_add, pow_add]
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by omega)

end SCGrowth
