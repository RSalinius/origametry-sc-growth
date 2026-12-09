# NOTES — Open Problem 5.1 (Hull, *Origametry*)

**OP 5.1.** ¿Cuál es el comportamiento asintótico de |SC(n)|? Aquí SC(n) es el conjunto de valores de C(α₀,…,α₂ₙ₋₁), el número de asignaciones MV válidas de un vértice plano de grado 2n. El libro dice que el crecimiento *parece exponencial* (p. 96 y 105 impresas).

## Hechos del libro (pp. impresas 91–96)
- Thm 5.26: 2ⁿ ≤ C ≤ 2·C(2n, n−1).
- Thm 5.28: recurrencias por bloques de ángulos iguales mínimos (factores C(k+2,(k+2)/2) o C(k+2,(k+1)/2)).
- **Thm 5.30** (prueba dejada como Diversion 5.5): SC(1) = {2} y, para n ≥ 2,
  SC(n) = ⋃_{k=1}^{n−1} ( C(2n−2k, n−k)·SC(k) ∪ C(2n−2k+1, n−k)·SC(k) ) ∪ {2·C(2n, n−1)}.

## Notación
- a_m = C(2m, m) y b_m = C(2m+1, m), con m ≥ 1. Son los dos "colores" de una parte de tamaño m.
- t_j = 2·C(2j, j−1), con j ≥ 1.

## Resultados (estado)

| # | Enunciado | Estado |
|---|---|---|
| L1 | **Estructura.** SC(n) = { t_j · ∏ᵢ c_{mᵢ} : j ≥ 1, j + Σ mᵢ = n, c_{mᵢ} ∈ {a_{mᵢ}, b_{mᵢ}} } (producto sobre un multiconjunto de partes bicoloreadas). | **Formalizado** (`SCGrowth.mem_SC_iff`, `SCGrowth/Defs.lean`; `lake build` OK 2026-11-28). |
| L2 | **Cota superior.** \|SC(n)\| ≤ B(n) := Σ_{s<n} p₂(s), con p₂ = particiones bicoloreadas. | Probado en papel (corolario de L1). En Lean se sustituye por U1. |
| U1 | \|SC(n)\| ≤ (n+1)·(n+1)^{2K}·(2n+3)^{⌊n/K⌋} para K ≥ 1. Partes pequeñas (< K): multiplicidades ≤ n. Partes grandes (≥ K): hay ≤ n/K. | **Formalizado** (`SCGrowth.card_SC_le`, `SCGrowth/Upper.lean`; 2026-11-28). |
| U2 | \|SC(n)\| ≤ (2n+3)^{3⌊√n⌋+4} (U1 con K = ⌊√n⌋+1). | **Formalizado** (`SCGrowth.card_SC_le_sqrt`; 2026-11-28). |
| U3 | ∀ε>0, (2n+3)^{3⌊√n⌋+4} ≤ (1+ε)ⁿ para n grande. | **Formalizado** (`SCGrowth.eventually_sqrt_pow_le`, `SCGrowth/Analytic.lean`; prueba elemental con log y ≤ y−1; 2026-11-28). |
| L4 | **Inyectividad.** Para un multiconjunto S de primos impares, S ↦ ∏_{p∈S} C(p, (p−1)/2) es inyectiva. | **Formalizado** (`SCGrowth.bprod_injective`, `SCGrowth/Injective.lean`; `lake build` OK 2026-11-28). Prueba: el primo máximo P de S cumple v_P(producto) = mult_S(P), porque v_P(C(P,·)) = 1 y los factores C(q,·) con q < P no tienen primos ≥ P. Luego se divide y se aplica inducción. |
| L5 | **Cota inferior.** \|SC(n)\| ≥ q(n−1) = #particiones de n−1 en partes de A = {(p−1)/2 : p primo impar}. | **Formalizado** (`two_mul_bprod_mem_SC`, `card_le_card_SC`, `pow_le_card_SC`; 2026-11-28). |
| T1 | **Superpolinomial.** ∀d, \|SC(n)\| ≥ c_d·n^d para n grande. | **Formalizado** (`SCGrowth.SC_superpoly : ∀ d, ∃ N, ∀ n ≥ N, n ^ d ≤ (SC n).card`; solo axiomas estándar; 2026-11-28). |
| T2 | **Subexponencial.** ∀ε>0, \|SC(n)\| ≤ (1+ε)ⁿ para n grande; es decir, log\|SC(n)\| = o(n). | **Formalizado** (`SCGrowth.SC_subexp`, `SCGrowth/Main.lean`; U2 + U3; 2026-11-28). |
| **Main** | `SC_growth`: T1 ∧ T2. | **Formalizado.** `lake build` OK (18264 jobs), sin `sorry`; `#print axioms` = [propext, Classical.choice, Quot.sound]. |
| R1 | C(2m+2, m+1) = 2·C(2m+1, m), es decir, f_a(m+1) = f_a(1)·f_b(m). | **Formalizado** (`cfac_false_succ`, `SCGrowth/Partitions.lean`; 2026-12-09). |
| R2 | **Reducción:** SC(n) = { t_j·2^r·∏_{m∈S} C(2m+1,m) : j ≥ 1, r ≥ 0, j + r + ΣS = n }; el color a desaparece. | **Formalizado** (`mem_SC_iff_part`; 2026-12-09). Verificado numéricamente para n ≤ 40. |
| R3 | \|SC(n)\| ≤ P(n) := Σ_{s<n} (n−s)·p(s), con p el número de particiones ordinarias. | **Formalizado** (`card_SC_le_partitions`; axiomas estándar; 2026-12-09). P(n) ≤ 2ⁿ−1 < (n+1)2^{n−2} para n ≥ 3: **formalizado** (`card_SC_lt_changHull`, `SCGrowth/ChangHull.lean`; 2026-12-09), así que mejora a Chang–Hull para todo n ≥ 3. A menos de un factor 4 del valor real para n ≤ 53. |
| T3 | Versión fina: exp(c₁√(n/log n)) ≤ \|SC(n)\| ≤ exp((π√(2/3)+o(1))√n) ≈ exp(2,565√n), vía R3 + Hardy–Ramanujan. | Probado en papel salvo constantes (asintótica estándar de particiones). No formalizado. |

**Conclusión:** |SC(n)| **no** crece exponencialmente. Es subexponencial y superpolinomial, del orden exp(Θ̃(√n)).

## Evidencia computacional (`scripts/sc_growth.py`, n ≤ 53)
- Reproduce la sucesión (5.2) para n = 1..15.
- Se cumple q(n−1) ≤ |SC(n)| ≤ B(n) para todo n ≤ 53.
- ln|SC(n)|/n baja hasta 0,28. ln|SC(n)|/√n sube despacio: 1,82 (n=15), 2,02 (n=40), 2,055 (n=53).
- |SC|/B → 0 (0,004 en n = 53): hay muchas colisiones entre productos, por ejemplo a₁·b₁ = 6 = a₂.

## Preguntas abiertas que quedan
- Q1 (conjetura): log|SC(n)| ~ c√n con 0 < c ≤ π√(2/3) ≈ 2,565. Datos: 2,05 en n = 53, creciendo despacio.
  - **Barrera de la cota inferior:** todo argumento de "primo propio" (triangular) admite a lo sumo π(2K+1) = O(K/log K) tamaños de parte ≤ K, así que no pasa de exp(c√(n/log n)). Para exp(c√n) hay que controlar colisiones sin inyectividad total.
  - **Lo que no está descartado:** un conteo de dimensiones (exponentes de tamaño ~√n en ~√n/log n primos) permite exp(Θ(√n)).
  - Tras R2, la pregunta es sobre las relaciones multiplicativas entre 2^r, t_j y C(2m+1, m).
- Q2 (resuelta 2026-12-08): Chang & Hull (2011, manuscrito, docs/fvfsequence.pdf) solo prueban Nₙ ≤ 3ⁿ⁻¹ y Nₙ ≤ (n+1)2ⁿ⁻² (su Thm 9), sospechan crecimiento exponencial y no dan cota inferior. Nuestro resultado es nuevo frente a ellos. Su Lema 7 es la identidad R1, pero solo la usan para quitar redundancia de la recursión.
- Q3: ¿dónde se publicó Chang–Hull? El PDF no lo dice, O'Rourke (2026) no lo cita y OEIS A156209 tampoco.
- OEIS A156209 (Hull, 2009): 39 términos, coinciden con los nuestros; no tiene FORMULA ni cotas. Se podrían aportar: términos hasta n = 53, la cota P(n) y el resultado asintótico.

## Alcance de la formalización
Se toma el Thm 5.30 como **definición** de SC(n). Formalizar C(α) y probar el Thm 5.30 (Diversion 5.5) sería una fase 2 opcional.
