import Mathlib

/-!
# Open Problem 5.1 (Hull, *Origametry*): definiciones y estructura de `SC n`

Tomamos el Teorema 5.30 del libro como **definición** de `SC n`:
SC(1) = {2},
SC(n) = ⋃_{k=1}^{n-1} ( C(2n-2k, n-k)·SC(k) ∪ C(2n-2k+1, n-k)·SC(k) ) ∪ {2·C(2n, n-1)}.
-/

namespace SCGrowth

/-- Factor de una parte de tamaño `m` y color `c`:
`false ↦ C(2m, m)`, `true ↦ C(2m+1, m)`. -/
def cfac (c : Bool) (m : ℕ) : ℕ :=
  if c then (2 * m + 1).choose m else (2 * m).choose m

/-- Término "superior" `t_j = 2·C(2j, j-1)`. -/
def top (j : ℕ) : ℕ := 2 * (2 * j).choose (j - 1)

/-- `SC n` según el Teorema 5.30 (con `SC 0 = ∅`). Para `n = 1` la unión es vacía
y queda `{top 1} = {2}`. -/
def SC (n : ℕ) : Finset ℕ :=
  if n = 0 then ∅ else
    insert (top n) ((Finset.Ico 1 n).attach.biUnion fun k =>
      (SC k.1).image (fun y => y * cfac false (n - k.1)) ∪
      (SC k.1).image (fun y => y * cfac true (n - k.1)))
termination_by n
decreasing_by exact (Finset.mem_Ico.mp k.2).2

/-- Peso de un multiconjunto de partes coloreadas. -/
def weight (s : Multiset (Bool × ℕ)) : ℕ := (s.map Prod.snd).sum

/-- Producto de los factores de un multiconjunto de partes coloreadas. -/
def prodFac (s : Multiset (Bool × ℕ)) : ℕ := (s.map fun p => cfac p.1 p.2).prod

/-- Ecuación de desplegado (para `n ≠ 0`). -/
theorem SC_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    SC n = insert (top n) ((Finset.Ico 1 n).attach.biUnion fun k =>
      (SC k.1).image (fun y => y * cfac false (n - k.1)) ∪
      (SC k.1).image (fun y => y * cfac true (n - k.1))) := by
  rw [SC, if_neg hn]

/-- Comprobación: `SC 1 = {2}`. -/
theorem SC_one : SC 1 = {2} := by
  rw [SC_of_ne_zero (by norm_num)]
  have h : Finset.Ico 1 1 = ∅ := by simp
  rw [h]
  simp [top]

@[simp] theorem weight_zero : weight 0 = 0 := by simp [weight]
@[simp] theorem prodFac_zero : prodFac 0 = 1 := by simp [prodFac]
theorem weight_cons (p : Bool × ℕ) (s : Multiset (Bool × ℕ)) :
    weight (p ::ₘ s) = p.2 + weight s := by simp [weight]
theorem prodFac_cons (p : Bool × ℕ) (s : Multiset (Bool × ℕ)) :
    prodFac (p ::ₘ s) = cfac p.1 p.2 * prodFac s := by simp [prodFac]

/-- **L1 (estructura).** `x ∈ SC n` si y solo si `x = top j * prodFac s` para algún
`j ≥ 1` y algún multiconjunto `s` de partes coloreadas de tamaño `≥ 1` con
`j + weight s = n`. -/
theorem mem_SC_iff {n x : ℕ} :
    x ∈ SC n ↔ ∃ (j : ℕ) (s : Multiset (Bool × ℕ)),
      1 ≤ j ∧ (∀ p ∈ s, 1 ≤ p.2) ∧ j + weight s = n ∧ x = top j * prodFac s := by
  induction n using Nat.strong_induction_on generalizing x with
  | _ n ih =>
  by_cases hn : n = 0
  · subst hn
    rw [SC, if_pos rfl]
    simp only [Finset.notMem_empty, false_iff]
    rintro ⟨j, s, hj, _, h, _⟩
    omega
  · rw [SC_of_ne_zero hn]
    simp only [Finset.mem_insert, Finset.mem_biUnion, Finset.mem_attach, true_and,
      Finset.mem_union, Finset.mem_image, Subtype.exists, Finset.mem_Ico]
    constructor
    · rintro (rfl | ⟨k, ⟨hk1, hkn⟩, ⟨y, hy, rfl⟩ | ⟨y, hy, rfl⟩⟩)
      · exact ⟨n, 0, by omega, by simp, by simp, by simp⟩
      · obtain ⟨j, s, hj, hs, hjs, rfl⟩ := (ih k hkn).1 hy
        refine ⟨j, (false, n - k) ::ₘ s, hj, ?_, ?_, ?_⟩
        · intro p hp
          rcases Multiset.mem_cons.1 hp with rfl | h
          · simp; omega
          · exact hs p h
        · rw [weight_cons]; simp; omega
        · rw [prodFac_cons]; simp; ring
      · obtain ⟨j, s, hj, hs, hjs, rfl⟩ := (ih k hkn).1 hy
        refine ⟨j, (true, n - k) ::ₘ s, hj, ?_, ?_, ?_⟩
        · intro p hp
          rcases Multiset.mem_cons.1 hp with rfl | h
          · simp; omega
          · exact hs p h
        · rw [weight_cons]; simp; omega
        · rw [prodFac_cons]; simp; ring
    · rintro ⟨j, s, hj, hs, hjs, rfl⟩
      by_cases h0 : s = 0
      · subst h0
        left
        simp at hjs
        subst hjs
        simp
      · right
        obtain ⟨p, hp⟩ := Multiset.exists_mem_of_ne_zero h0
        obtain ⟨s', rfl⟩ := Multiset.exists_cons_of_mem hp
        have hp1 := hs p hp
        rw [weight_cons] at hjs
        have hs' : ∀ q ∈ s', 1 ≤ q.2 := fun q hq => hs q (Multiset.mem_cons_of_mem hq)
        have hmem : top j * prodFac s' ∈ SC (n - p.2) :=
          (ih (n - p.2) (by omega)).2 ⟨j, s', hj, hs', by omega, rfl⟩
        refine ⟨n - p.2, ⟨by omega, by omega⟩, ?_⟩
        have hnk : n - (n - p.2) = p.2 := by omega
        rw [prodFac_cons]
        cases hc : p.1
        · left
          exact ⟨_, hmem, by rw [hnk]; ring⟩
        · right
          exact ⟨_, hmem, by rw [hnk]; ring⟩

#eval (List.range 9).map fun n => (SC n).card

end SCGrowth
