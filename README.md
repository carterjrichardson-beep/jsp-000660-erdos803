# Erdős Problem 803 (JSP-000660): a sorry-free Lean 4 disproof

## The problem

Erdős and Simonovits asked the following. Is it true that for every `m ≥ 1`, if `n` is large
enough, any graph on `n` vertices with at least `n log n` edges contains an `O(1)`-balanced
subgraph with `m` vertices and `≫ m log m` edges, where the implied constants are absolute?

A graph is `D`-balanced if its maximum degree is at most `D` times its minimum degree.

The answer is **no**. Alon (*Problems and results in extremal combinatorics II*, 2008) proved a
stronger quantitative negative result. This repo proves the Formal Conjectures statement false.

## Formal statement

The statement is copied verbatim from Formal Conjectures,
`FormalConjectures/ErdosProblems/803.lean`:

```lean
open scoped Classical in
theorem erdos_803 :
    ¬ ∃ (D c : ℝ), 0 < c ∧ ∀ m ≥ 1, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (n : ℝ) * log n ≤ G.edgeSet.ncard →
        ∃ H : G.Subgraph, H.verts.ncard = m ∧ IsBalanced H.coe D ∧
          c * m * log m ≤ H.edgeSet.ncard
```

The definition is also copied verbatim, with the Apache-2.0 notice, from FC's
`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Balanced.lean`:

```lean
def IsBalanced (G : SimpleGraph V) (D : ℝ) [DecidableRel G.Adj] : Prop :=
    G.maxDegree <= D * G.minDegree
```

**Statement correspondence.** The FC statement is the erdosproblems.com wording, quantifier by
quantifier:
* "the implied constants are absolute" becomes `∃ D c` placed before `∀ m`;
* "if n is sufficiently large" becomes `∀ᶠ n in atTop`;
* "a subgraph with m vertices" becomes `H : G.Subgraph` with `H.verts.ncard = m`;
* `log` is the natural logarithm.

Its negation is the answer **No** recorded for JSP-000660.

Because `m` is fixed before `n → ∞`, a graph without short "dense spots" is enough to refute it.
The balance condition is never needed: the bound below holds for **every** `m`-vertex subgraph.
Alon's theorem is stronger than what is proved here. It is FC's separate `erdos_803.variants.alon`,
which this repo does not prove.

## Proof outline

Call `G` **`g`-sparse** if every nonempty vertex set `S` with `|S| ≤ g` contains a vertex with at
most one neighbour in `S`. Equivalently, `G` has no cycle of length `≤ g`, but the proof never uses
walks or cycles.

1. **Peeling** (`card_edgesIn_lt`). In a `g`-sparse graph, a nonempty set of at most `g` vertices
   spans fewer edges than it has vertices. Repeatedly remove a vertex of inner degree `≤ 1`.
   * Consequence (`subgraph_edges_lt`): any subgraph `H` with `m ≤ g` vertices has `< m` edges.
2. **Path following** (`no_bad_set`). In a `g`-sparse graph, no set `T` with `|T| ≤ g` has a vertex
   `u` with `≥ 1` neighbour in `T` while every other vertex has `≥ 2` neighbours in `T`.
3. **Adding a far edge** (`sparse_addEdge`). Let `nbhd u r` be the ball of radius `r`, built as
   iterated neighbourhood finsets. If `v ∉ nbhd u g`, then `G + uv` is still `g`-sparse.
   * A violating set `S` must contain `u`. The sets `S ∩ nbhd u r` stabilise at some `r < |S|`
     (`exists_closed`).
   * That gives a set `T ∌ v` closed under neighbours in `S`, which step 2 rules out.
4. **Maximal graph** (`exists_sparse`). Among `g`-sparse graphs with maximum degree `≤ d`, take one
   with the most edges.
   * Any two vertices of degree `< d` are within distance `g`, otherwise step 3 adds an edge
     between them.
   * So all of them lie in one ball of size `≤ (d+1)^g` (`card_nbhd_le`). This gives
     `2|E| ≥ d·(N − (d+1)^g)`.
5. **Numbers.**
   * Given `c > 0`, take `m = ⌈exp(1/c)⌉ + 1`, so that `m < c·m·log m` (`exists_m`).
   * Take `N = 2^k` and `d = 4k`, with `k` large enough that `2(4k+1)^m ≤ 2^k` (`exists_large`).
     Then `|E| ≥ k·2^k ≥ N log N`.
   * Every `m`-vertex subgraph has `< m < c·m·log m` edges, whatever `D` is.

## Build and check

You need the Lean toolchain `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b…`. Both are
pinned in `lean-toolchain` and `lakefile.toml`.

```
lake exe cache get   # fetch Mathlib build cache
lake build           # builds Erdos803/Main.lean; prints the axioms
```

Or run `lake env lean Erdos803/Main.lean`.

Axioms output:

```
'Erdos803.erdos_803' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The proof uses no `sorry`, `admit`, `native_decide`, axiom declarations, or `set_option`. It
compiles with no warnings.

`extras/Erdos803WithFC.lean` is the same proof, except that it imports FC's own `IsBalanced`
instead of the verbatim copy. It compiles in the verifier's FC workspace (vendored FC `6adcbe13…`),
with the same axioms.

## Files

* `Erdos803/Main.lean`: the proof (518 lines).
* `extras/Erdos803WithFC.lean`: the cross-check variant that imports FC.
* `PROVENANCE.md`: the sources used.

## References

* N. Alon, *Problems and results in extremal combinatorics. II*, Discrete Math. 308 (2008),
  4460–4472. This is the mathematical solution (a stronger result).
* P. Erdős, M. Simonovits, *Some extremal problems in graph theory*, Combinatorial theory and its
  applications I–III (Balatonfüred, 1969), 1970, 377–390. This is the source of the problem.
* P. Erdős, H. Sachs, *Reguläre Graphen gegebener Taillenweite mit minimaler Knotenzahl* (1963).
  This is the classical "maximal graph" idea behind step 4.
* Formal Conjectures, `FormalConjectures/ErdosProblems/803.lean` (google-deepmind/formal-conjectures).
* [erdosproblems.com/803](https://www.erdosproblems.com/803)
