# SCGrowth — Open Problem 5.1 of *Origametry* (T. C. Hull)

*English · [Español](README.es.md)*

A Lean 4 + Mathlib formalization of the asymptotic growth of |SC(n)|, the number of
distinct values taken by C(α), the number of valid mountain-valley assignments of a
flat-foldable vertex of degree 2n ([OEIS A156209](https://oeis.org/A156209)).

Hull's book and Chang–Hull (2011) suggested that |SC(n)| grows exponentially; the best
previous bound was |SC(n)| ≤ (n+1)·2ⁿ⁻². We show that it does not.

## Main results

| Result | Lean name | File |
|---|---|---|
| **Superpolynomial:** ∀ d, nᵈ ≤ \|SC(n)\| for large n | `SC_superpoly` | `SCGrowth/Lower.lean` |
| **Subexponential:** ∀ ε > 0, \|SC(n)\| ≤ (1+ε)ⁿ for large n | `SC_subexp` | `SCGrowth/Main.lean` |
| Both together | `SC_growth` | `SCGrowth/Main.lean` |
| **Partition bound:** \|SC(n)\| ≤ Σ_{s<n} (n−s)·p(s) | `card_SC_le_partitions` | `SCGrowth/Partitions.lean` |
| **Beats Chang–Hull:** \|SC(n)\| < (n+1)·2ⁿ⁻² for n ≥ 3 | `card_SC_lt_changHull` | `SCGrowth/ChangHull.lean` |

Key ideas:

- **Structure** (`mem_SC_iff`): unwinding Hull's recursion, SC(n) is the set of products
  t_j · ∏ f_c(m_i) indexed by two-coloured partitions, with t_j = 2·C(2j, j−1),
  f_a(m) = C(2m, m) and f_b(m) = C(2m+1, m).
- **Reduction** (`mem_SC_iff_part`): the identity C(2m+2, m+1) = 2·C(2m+1, m) removes one
  colour, so SC(n) = { t_j · 2ʳ · ∏ C(2m+1, m) : j + r + Σm = n } is indexed by ordinary
  partitions.
- **Lower bound** (`bprod_injective`): products of C(p, (p−1)/2) over multisets of odd
  primes are pairwise distinct, by reading off p-adic valuations from the largest prime
  down.

On paper (not formalized), Hardy–Ramanujan gives
exp(c√(n/log n)) ≤ |SC(n)| ≤ exp((π√(2/3) + o(1))√n) ≈ exp(2.565√n).
We conjecture log|SC(n)| ~ c√n; the data give log|SC(n)|/√n ≈ 2.05 at n = 53.

## Verification

- The whole project builds with no `sorry`, `admit`, new `axiom` or `native_decide`.
- `#print axioms` on the main theorems reports only `propext`, `Classical.choice` and
  `Quot.sound`.
- **Scope:** the Lean code is about the recursively defined set (`SC n` in the code,
  SC_rec(n) in the paper). The bridge to origami, SC(n) = SC_rec(n) (Hull's
  Theorem 5.30), is proved **on paper** in the write-up (Theorem 2.6). Its only
  geometric input is Hull's published recursion for C(α) on blocks of equal angles
  (Theorems 5.26 and 5.28 of the book, on cones). Formalizing C(α) and that bridge is
  future work.

Build:

```sh
lake exe cache get
lake build
```

## Repository layout

- `SCGrowth/` — Lean sources (`Defs`, `Injective`, `Lower`, `Upper`, `Analytic`,
  `Partitions`, `ChangHull`, `Main`).
- `paper/` — write-up in English (`sc_growth_en.tex/.pdf`) and Spanish
  (`sc_growth.tex/.pdf`).
- `scripts/sc_growth.py` — exact computation of |SC(n)| (reproduces the sequence up to
  n = 53).
- `NOTES.md` — detailed status of every lemma and open questions (in Spanish).
- `AGENTS.md`, `.claude/agents/` — working rules for the AI-assisted workflow.

## References

- T. C. Hull, *Origametry: Mathematical Methods in Paper Folding*, Cambridge University
  Press, 2020 (Open Problem 5.1).
- E. Chang and T. C. Hull, *The flat vertex fold sequences*, manuscript, 2011.
- T. C. Hull, *Counting mountain-valley assignments for flat folds*, Ars Combinatoria 67
  (2003), 175–188.

Author: Ricardo Salinas H.
