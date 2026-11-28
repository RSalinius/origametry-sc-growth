# SCGrowth — Open Problem 5.1 de *Origametry* (T. C. Hull)

Formalización en Lean 4 + Mathlib del comportamiento asintótico de |SC(n)|, el número de
valores distintos que toma C(α), la cantidad de asignaciones MV válidas de un vértice plano
de grado 2n.

**Resultado principal** (`SCGrowth.SC_growth`, `SCGrowth/Main.lean`): |SC(n)| es
superpolinomial (∀d, nᵈ ≤ |SC(n)| para n grande) y subexponencial (∀ε>0,
|SC(n)| ≤ (1+ε)ⁿ para n grande). En particular, no crece exponencialmente.

- Se toma el Teorema 5.30 del libro como definición de `SC n`.
- Estado detallado y preguntas abiertas: `NOTES.md`. Reglas de trabajo: `AGENTS.md`.
- Compilar: `lake exe cache get && lake build`.
