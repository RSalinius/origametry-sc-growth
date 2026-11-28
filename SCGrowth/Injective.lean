import SCGrowth.Defs

/-!
# L4: inyectividad de productos de binomiales `C(p, (p-1)/2)` sobre primos impares

Si `S` es un multiconjunto de primos impares, el producto `∏_{p ∈ S} C(p, (p-1)/2)`
determina `S`. Idea: el primo máximo `P` aparece con valoración `P`-ádica exactamente
`count P S`, porque `v_P(C(P, m)) = 1` y los factores `C(q, ·)` con `q < P` no tienen
factores primos `≥ P`. Se cancela un factor y se aplica inducción.
-/

namespace SCGrowth

/-- Producto de los factores `C(p, (p-1)/2)` sobre un multiconjunto `S`. -/
def bprod (S : Multiset ℕ) : ℕ := (S.map fun p => p.choose ((p - 1) / 2)).prod

/-- Para `p` impar, `C(p, (p-1)/2)` es el factor de color `true` de la parte `(p-1)/2`. -/
theorem choose_half_eq_cfac {p : ℕ} (hp : p % 2 = 1) :
    p.choose ((p - 1) / 2) = cfac true ((p - 1) / 2) := by
  unfold cfac
  have : 2 * ((p - 1) / 2) + 1 = p := by omega
  simp [this]

/-- Todo factor primo de `C(p, m)` es `≤ p`, para `m ≤ p`.
(Sin `m ≤ p` es falso: `C(p, m) = 0` y todo primo divide a `0`.) -/
theorem le_of_prime_dvd_choose {p m q : ℕ} (hq : q.Prime) (hm : m ≤ p)
    (h : q ∣ p.choose m) : q ≤ p := by
  have h1 := Nat.choose_mul_factorial_mul_factorial hm
  have : q ∣ p.factorial := by
    rw [← h1]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h _) _
  exact (hq.dvd_factorial).1 this

/-- `v_p(C(p, m)) = 1` para `p` primo y `0 < m < p`. -/
theorem padicValNat_choose_prime {p m : ℕ} (hp : p.Prime) (hm0 : 0 < m) (hmp : m < p) :
    padicValNat p (p.choose m) = 1 := by
  have := Fact.mk hp
  have hd : p ∣ p.choose m := hp.dvd_choose_self hm0.ne' hmp
  have hne : p.choose m ≠ 0 := (Nat.choose_pos hmp.le).ne'
  have h1 := Nat.choose_mul_factorial_mul_factorial hmp.le
  have hnd : ¬ p ^ 2 ∣ p.choose m := by
    intro h2
    have hpf : p ∣ (p - 1).factorial := by
      have h3 : p ^ 2 ∣ p.factorial := by
        rw [← h1]; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right h2 _) _
      have hf : p.factorial = p * (p - 1).factorial := by
        have := Nat.mul_factorial_pred (n := p) hp.pos.ne'
        exact this.symm
      rw [hf, pow_two] at h3
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos h3
    have := (hp.dvd_factorial).1 hpf
    have := hp.two_le
    omega
  have hge : 1 ≤ padicValNat p (p.choose m) := by
    rw [Nat.padicValNat_def]; exact one_le_multiplicity_of_dvd hne hd
  by_contra hne1
  have : 2 ≤ padicValNat p (p.choose m) := by omega
  rw [Nat.padicValNat_def] at this
  exact hnd ((multiplicity_dvd_iff_le hne).2 this)

/-- Valoración del producto en un primo `P` que acota a todos los elementos. -/
theorem padicValNat_bprod {P : ℕ} {S : Multiset ℕ} (hP : P.Prime)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≤ P) (hP2 : P ≠ 2) :
    padicValNat P (bprod S) = S.count P := by
  have := Fact.mk hP
  induction S using Multiset.induction_on with
  | empty => simp [bprod, Nat.padicValNat_def]
  | cons a S ih =>
    have haS := hS a (Multiset.mem_cons_self a S)
    have ih' := ih (fun p hp => hS p (Multiset.mem_cons_of_mem hp))
    have hb : bprod (a ::ₘ S) = a.choose ((a - 1) / 2) * bprod S := by simp [bprod]
    have hbne : bprod S ≠ 0 := by
      unfold bprod
      apply Multiset.prod_ne_zero
      intro hz
      obtain ⟨x, hx, hx0⟩ := Multiset.mem_map.1 hz
      have := (hS x (Multiset.mem_cons_of_mem hx)).1
      exact (Nat.choose_pos (by omega : (x - 1) / 2 ≤ x)).ne' hx0
    have hcne : a.choose ((a - 1) / 2) ≠ 0 :=
      (Nat.choose_pos (by omega)).ne'
    rw [hb, Nat.padicValNat_def, Nat.multiplicity_mul hcne hbne, ← Nat.padicValNat_def, ← Nat.padicValNat_def, ih']
    by_cases haP : a = P
    · subst haP
      have h3 : 3 ≤ a := by have := haS.1.two_le; omega
      rw [padicValNat_choose_prime hP (by omega) (by omega)]
      simp [Multiset.count_cons_self]; omega
    · have hlt : a < P := lt_of_le_of_ne haS.2.2 haP
      have : padicValNat P (a.choose ((a - 1) / 2)) = 0 := by
        rw [Nat.padicValNat_def]
        apply multiplicity_eq_zero_of_not_dvd
        intro hd
        have := le_of_prime_dvd_choose hP (by omega) hd
        omega
      rw [this, Multiset.count_cons_of_ne (Ne.symm haP)]
      simp

theorem bprod_cons (a : ℕ) (S : Multiset ℕ) :
    bprod (a ::ₘ S) = a.choose ((a - 1) / 2) * bprod S := by simp [bprod]

theorem bprod_injective_aux : ∀ (n : ℕ) (S T : Multiset ℕ), S.card + T.card = n →
    (∀ p ∈ S, p.Prime ∧ p ≠ 2) → (∀ p ∈ T, p.Prime ∧ p ≠ 2) →
    bprod S = bprod T → S = T := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S T hn hS hT h
  by_cases hne : S + T = 0
  · rw [_root_.add_eq_zero] at hne
    rw [hne.1, hne.2]
  obtain ⟨P, hPm, hPmax⟩ := Multiset.exists_max_image id hne
  have hPST : ∀ p ∈ S + T, p.Prime ∧ p ≠ 2 := by
    intro p hp
    rcases Multiset.mem_add.1 hp with hp | hp
    · exact hS p hp
    · exact hT p hp
  obtain ⟨hPp, hP2⟩ := hPST P hPm
  have hS' : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≤ P := fun p hp =>
    ⟨(hS p hp).1, (hS p hp).2, hPmax p (Multiset.mem_add.2 (Or.inl hp))⟩
  have hT' : ∀ p ∈ T, p.Prime ∧ p ≠ 2 ∧ p ≤ P := fun p hp =>
    ⟨(hT p hp).1, (hT p hp).2, hPmax p (Multiset.mem_add.2 (Or.inr hp))⟩
  have hc : S.count P = T.count P := by
    rw [← padicValNat_bprod hPp hS' hP2, ← padicValNat_bprod hPp hT' hP2, h]
  have hPS : P ∈ S ∧ P ∈ T := by
    rcases Multiset.mem_add.1 hPm with hp | hp
    · refine ⟨hp, ?_⟩
      rw [← Multiset.count_pos] at hp ⊢
      omega
    · refine ⟨?_, hp⟩
      rw [← Multiset.count_pos] at hp ⊢
      omega
  obtain ⟨S', rfl⟩ := Multiset.exists_cons_of_mem hPS.1
  obtain ⟨T', rfl⟩ := Multiset.exists_cons_of_mem hPS.2
  rw [bprod_cons, bprod_cons] at h
  have hpos : 0 < P.choose ((P - 1) / 2) :=
    Nat.choose_pos (by omega)
  have h2 := Nat.eq_of_mul_eq_mul_left hpos h
  have hcard : S'.card + T'.card < n := by
    simp at hn; omega
  have := ih _ hcard S' T' rfl
    (fun p hp => hS p (Multiset.mem_cons_of_mem hp))
    (fun p hp => hT p (Multiset.mem_cons_of_mem hp)) h2
  rw [this]

/-- **L4.** El producto `bprod` es inyectivo sobre multiconjuntos de primos impares. -/
theorem bprod_injective {S T : Multiset ℕ}
    (hS : ∀ p ∈ S, p.Prime ∧ p ≠ 2) (hT : ∀ p ∈ T, p.Prime ∧ p ≠ 2)
    (h : bprod S = bprod T) : S = T :=
  bprod_injective_aux _ S T rfl hS hT h

end SCGrowth
