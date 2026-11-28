# AGENTS.md — Reglas de trabajo

Proyecto: investigar un problema abierto de *Origametry* (Thomas C. Hull, `docs/Origametry (1).pdf`) mediante **demostraciones matemáticas puras**, formalizadas en Lean 4 + Mathlib. El cómputo es solo auxiliar.

## Roles

| Agente | Modelo | Función |
|---|---|---|
| **Opus** (sesión principal) | opus | Razonamiento matemático profundo, estrategia de demostración, descomposición en lemas, búsqueda de invariantes y contraejemplos, revisión crítica de todo lo que devuelven los subagentes. |
| `explorador` | haiku | Lee secciones puntuales del PDF (por páginas), busca lemas/definiciones en Mathlib, resume logs. |
| `formalizador` | sonnet | Traduce a Lean 4 los bocetos de Opus, itera tácticas, ejecuta `lake build`. |
| `programador` | sonnet | Scripts Python pequeños con timeout corto para probar casos o buscar contraejemplos. |

## Reglas

1. **Ahorro de tokens**: Opus nunca lee el PDF completo ni logs largos directamente; delega en `explorador` con rangos de páginas concretos.
2. **Opus diseña, los subagentes ejecutan**: todo enunciado que vaya a Lean lo fija Opus (con hipótesis exactas) junto con un boceto de demostración dividido en lemas.
3. **Escalada**: si `formalizador` falla **2 veces seguidas** en un paso no trivial de tipos o lógica, se detiene y devuelve a Opus el error exacto de Lean, el goal, el contexto local mínimo y los intentos realizados. Opus interviene (reformula el lema, cambia la representación o divide el paso).
4. **Verificación**: prohibido asumir que un lema compila sin confirmación real de `lake build` (salida pegada). Sin `sorry`, `admit`, `axiom` nuevos ni `native_decide` en resultados declarados como probados.
5. **Evidencia computacional ≠ demostración**: los resultados de `programador` solo orientan conjeturas o refutan con contraejemplos explícitos; nunca sustituyen una prueba.
6. **Registro**: los resultados matemáticos (enunciados, estado: conjetura / probado en papel / formalizado) se anotan en `NOTES.md` cuando exista el proyecto.
7. **Cambios de entorno**: no se cambia la versión de Lean/Mathlib ni se instalan paquetes sin autorización del usuario.
