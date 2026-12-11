# SCGrowth — Open Problem 5.1 de *Origametry* (T. C. Hull)

*[English](README.md) · Español*

Formalización en Lean 4 + Mathlib del crecimiento asintótico de |SC(n)|, el número de
valores distintos que toma C(α), la cantidad de asignaciones de montañas y valles válidas
de un vértice plano plegable de grado 2n ([OEIS A156209](https://oeis.org/A156209)).

El libro de Hull y Chang–Hull (2011) sugerían que |SC(n)| crece exponencialmente; la mejor
cota previa era |SC(n)| ≤ (n+1)·2ⁿ⁻². Demostramos que no es así.

## Resultados principales

| Resultado | Nombre en Lean | Archivo |
|---|---|---|
| **Superpolinomial:** ∀ d, nᵈ ≤ \|SC(n)\| para n grande | `SC_superpoly` | `SCGrowth/Lower.lean` |
| **Subexponencial:** ∀ ε > 0, \|SC(n)\| ≤ (1+ε)ⁿ para n grande | `SC_subexp` | `SCGrowth/Main.lean` |
| Ambos a la vez | `SC_growth` | `SCGrowth/Main.lean` |
| **Cota por particiones:** \|SC(n)\| ≤ Σ_{s<n} (n−s)·p(s) | `card_SC_le_partitions` | `SCGrowth/Partitions.lean` |
| **Mejora a Chang–Hull:** \|SC(n)\| < (n+1)·2ⁿ⁻² para n ≥ 3 | `card_SC_lt_changHull` | `SCGrowth/ChangHull.lean` |

Ideas clave:

- **Estructura** (`mem_SC_iff`): desplegando la recursión de Hull, SC(n) es el conjunto de
  productos t_j · ∏ f_c(m_i) indexados por particiones bicoloreadas, con
  t_j = 2·C(2j, j−1), f_a(m) = C(2m, m) y f_b(m) = C(2m+1, m).
- **Reducción** (`mem_SC_iff_part`): la identidad C(2m+2, m+1) = 2·C(2m+1, m) elimina un
  color, así que SC(n) = { t_j · 2ʳ · ∏ C(2m+1, m) : j + r + Σm = n } queda indexado por
  particiones ordinarias.
- **Cota inferior** (`bprod_injective`): los productos de C(p, (p−1)/2) sobre
  multiconjuntos de primos impares son todos distintos; se leen las valoraciones p-ádicas
  desde el primo más grande hacia abajo.

En papel (sin formalizar), Hardy–Ramanujan da
exp(c√(n/log n)) ≤ |SC(n)| ≤ exp((π√(2/3) + o(1))√n) ≈ exp(2,565√n).
Conjeturamos log|SC(n)| ~ c√n; los datos dan log|SC(n)|/√n ≈ 2,05 en n = 53.

## Verificación

- Todo el proyecto compila sin `sorry`, `admit`, `axiom` nuevos ni `native_decide`.
- `#print axioms` sobre los teoremas principales muestra solo `propext`,
  `Classical.choice` y `Quot.sound`.
- **Alcance:** el código Lean trata del conjunto definido por la recursión (`SC n` en el
  código, SC_rec(n) en el paper). El puente con el origami, SC(n) = SC_rec(n)
  (Teorema 5.30 de Hull), está probado **en papel** en el artículo (Teorema 2.6). Su
  única entrada geométrica es la recurrencia publicada de Hull para C(α) en bloques de
  ángulos iguales (Teoremas 5.26 y 5.28 del libro, en conos). Formalizar C(α) y ese
  puente queda como trabajo futuro.

Compilar:

```sh
lake exe cache get
lake build
```

## Estructura del repositorio

- `SCGrowth/` — fuentes Lean (`Defs`, `Injective`, `Lower`, `Upper`, `Analytic`,
  `Partitions`, `ChangHull`, `Main`).
- `paper/` — artículo en español (`sc_growth.tex/.pdf`) e inglés
  (`sc_growth_en.tex/.pdf`).
- `scripts/sc_growth.py` — cálculo exacto de |SC(n)| (reproduce la sucesión hasta
  n = 53).
- `NOTES.md` — estado detallado de cada lema y preguntas abiertas.
- `AGENTS.md`, `.claude/agents/` — reglas del flujo de trabajo asistido por IA.

## Referencias

- T. C. Hull, *Origametry: Mathematical Methods in Paper Folding*, Cambridge University
  Press, 2020 (Open Problem 5.1).
- E. Chang y T. C. Hull, *The flat vertex fold sequences*, manuscrito, 2011.
- T. C. Hull, *Counting mountain-valley assignments for flat folds*, Ars Combinatoria 67
  (2003), 175–188.

Autor: Ricardo Salinas H.
