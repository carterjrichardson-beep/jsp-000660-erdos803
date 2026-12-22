/-
The definition in the section marked "Copied verbatim from Formal Conjectures"
(`SimpleGraph.IsBalanced`) and the statement of `Erdos803.erdos_803` are taken verbatim from
google-deepmind/formal-conjectures (files
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Balanced.lean and
FormalConjectures/ErdosProblems/803.lean), which carry the following notice
(Copyright 2025 for Balanced.lean, Copyright 2026 for 803.lean):

  Copyright 2025-2026 The Formal Conjectures Authors.

  Licensed under the Apache License, Version 2.0 (the "License");
  you may not use this file except in compliance with the License.
  You may obtain a copy of the License at

      https://www.apache.org/licenses/LICENSE-2.0

  Unless required by applicable law or agreed to in writing, software
  distributed under the License is distributed on an "AS IS" BASIS,
  WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
  See the License for the specific language governing permissions and
  limitations under the License.

Everything else in this file (the construction and the proof) is original.
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Subgraph
import Mathlib.Data.Set.Card

/-! ## Copied verbatim from Formal Conjectures -/

open Fintype

namespace SimpleGraph

variable {V : Type*} [Fintype V]

/--
We call a graph $D$-balanced (or $D$-almost-regular) if the maximum degree is at most $D$ times the
minimum degree.
-/
def IsBalanced (G : SimpleGraph V) (D : ℝ) [DecidableRel G.Adj] : Prop :=
    G.maxDegree <= D * G.minDegree

end SimpleGraph

/-! ## The proof (original work)

Idea. In the formal statement `m` is fixed before `n → ∞`. Fix `g = m`. We build graphs with
`≥ n log n` edges that are *`g`-sparse*: every nonempty vertex set `S` with `|S| ≤ g` has a vertex
with at most one neighbour in `S`. In such a graph every set of `m` vertices spans at most `m - 1`
edges. So every `m`-vertex subgraph, balanced or not, has fewer than `c · m · log m` edges once
`log m > 1 / c`.

The graphs: among `g`-sparse graphs on `Fin N` with maximum degree `≤ d`, take one with the most
edges. If a vertex `v` lies outside the radius-`g` ball around `u`, adding the edge `uv` keeps the
graph `g`-sparse. So all vertices of degree `< d` lie in a single ball, which has at most
`(d + 1) ^ g` vertices.
-/

namespace Erdos803

open Finset

section Sparse

open Classical SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The number of neighbours of `w` inside `S`. -/
noncomputable def innerDeg (G : SimpleGraph V) (S : Finset V) (w : V) : ℕ :=
  (S.filter (G.Adj w)).card

/-- The degree of `w`. -/
noncomputable def deg (G : SimpleGraph V) (w : V) : ℕ :=
  (univ.filter (G.Adj w)).card

/-- `G` is `g`-sparse: every nonempty set of at most `g` vertices contains a vertex with at most
one neighbour in the set. -/
def Sparse (G : SimpleGraph V) (g : ℕ) : Prop :=
  ∀ S : Finset V, S.Nonempty → S.card ≤ g → ∃ w ∈ S, innerDeg G S w ≤ 1

/-- The edges of `G` with both ends in `S`. -/
noncomputable def edgesIn (G : SimpleGraph V) (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∀ v ∈ e, v ∈ S)

variable (G : SimpleGraph V)

lemma edgesIn_empty : edgesIn G ∅ = ∅ := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    simp only [edgesIn, mem_filter, Finset.notMem_empty, iff_false, not_and]
    exact fun _ h => h a (Sym2.mem_mk_left a b)

lemma card_edgesIn_le (S : Finset V) (v : V) :
    (edgesIn G S).card ≤ (edgesIn G (S.erase v)).card + innerDeg G S v := by
  have hsub : edgesIn G S ⊆
      edgesIn G (S.erase v) ∪ (S.filter (G.Adj v)).image (fun w => s(v, w)) := by
    intro e he
    simp only [edgesIn, mem_filter, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨hE, hS⟩ := he
    by_cases hv : v ∈ e
    · apply mem_union_right
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hv
      exact mem_image.2 ⟨w, mem_filter.2 ⟨hS w (Sym2.mem_mk_right v w), hE⟩, rfl⟩
    · apply mem_union_left
      simp only [edgesIn, mem_filter, SimpleGraph.mem_edgeFinset, mem_erase]
      exact ⟨hE, fun x hx => ⟨fun h => hv (h ▸ hx), hS x hx⟩⟩
  calc (edgesIn G S).card
      ≤ (edgesIn G (S.erase v) ∪ (S.filter (G.Adj v)).image (fun w => s(v, w))).card :=
        card_le_card hsub
    _ ≤ (edgesIn G (S.erase v)).card + ((S.filter (G.Adj v)).image (fun w => s(v, w))).card :=
        card_union_le _ _
    _ ≤ (edgesIn G (S.erase v)).card + innerDeg G S v := by
        unfold innerDeg; gcongr; exact card_image_le

variable {G}

/-- Peeling: in a `g`-sparse graph, a nonempty set of at most `g` vertices spans fewer edges
than it has vertices. -/
lemma card_edgesIn_lt {g : ℕ} (hG : Sparse G g) :
    ∀ n, ∀ S : Finset V, S.card = n → S.Nonempty → n ≤ g → (edgesIn G S).card < n := by
  intro n
  induction n with
  | zero => intro S hS hne _; simp_all
  | succ n ih =>
    intro S hS hne hg
    obtain ⟨w, hw, hw1⟩ := hG S hne (hS ▸ hg)
    have h1 := card_edgesIn_le G S w
    have hcard : (S.erase w).card = n := by rw [card_erase_of_mem hw, hS]; rfl
    rcases (S.erase w).eq_empty_or_nonempty with h | h
    · have h0 : (S.erase w).card = 0 := by rw [h]; rfl
      have hloop : innerDeg G S w ≤ (S.erase w).card := by
        unfold innerDeg
        refine card_le_card fun x hx => ?_
        rw [mem_filter] at hx
        exact mem_erase.2 ⟨(G.ne_of_adj hx.2).symm, hx.1⟩
      rw [h, edgesIn_empty, Finset.card_empty] at h1
      omega
    · have := ih (S.erase w) hcard h (by omega)
      omega

omit [Fintype V] in
/-- No set `T` with `|T| ≤ g` can have one vertex `u` with at least one neighbour in `T` and all
other vertices with at least two neighbours in `T`. Proof: follow the path that starts at `u`. -/
lemma no_bad_set {g : ℕ} (hG : Sparse G g) :
    ∀ n, ∀ T : Finset V, T.card = n → n ≤ g → ∀ u ∈ T,
      (∀ t ∈ T, t ≠ u → 2 ≤ innerDeg G T t) → 1 ≤ innerDeg G T u → False := by
  intro n
  induction n with
  | zero => intro T hT _ u hu; simp_all
  | succ n ih =>
    intro T hT hg u hu hall hu1
    obtain ⟨w, hw, hw1⟩ := hG T ⟨u, hu⟩ (hT ▸ hg)
    have hwu : w = u := by
      by_contra hne
      have := hall w hw hne
      omega
    subst hwu
    have hcard1 : (T.filter (G.Adj w)).card = 1 := by unfold innerDeg at hw1 hu1; omega
    obtain ⟨x, hx⟩ := card_eq_one.1 hcard1
    have hxmem : x ∈ T.filter (G.Adj w) := by rw [hx]; exact mem_singleton_self x
    rw [mem_filter] at hxmem
    have hxw : x ≠ w := (G.ne_of_adj hxmem.2).symm
    have hT' : (T.erase w).card = n := by rw [card_erase_of_mem hu, hT]; rfl
    refine ih (T.erase w) hT' (by omega) x (mem_erase.2 ⟨hxw, hxmem.1⟩) ?_ ?_
    · intro t ht htx
      have htT := mem_of_mem_erase ht
      have htw := ne_of_mem_erase ht
      have hnot : w ∉ T.filter (G.Adj t) := by
        intro h
        rw [mem_filter] at h
        have : t ∈ T.filter (G.Adj w) := mem_filter.2 ⟨htT, h.2.symm⟩
        rw [hx, mem_singleton] at this
        exact htx this
      have : innerDeg G (T.erase w) t = innerDeg G T t := by
        unfold innerDeg
        rw [filter_erase, erase_eq_of_notMem hnot]
      rw [this]
      exact hall t htT htw
    · have h2 := hall x hxmem.1 hxw
      have : innerDeg G T x - 1 ≤ innerDeg G (T.erase w) x := by
        unfold innerDeg
        rw [filter_erase]
        exact pred_card_le_card_erase
      omega

/-- The ball of radius `r` around `u`. -/
noncomputable def nbhd (G : SimpleGraph V) (u : V) : ℕ → Finset V
  | 0 => {u}
  | r + 1 => nbhd G u r ∪ (nbhd G u r).biUnion (fun w => univ.filter (G.Adj w))

lemma nbhd_mono (u : V) : Monotone (nbhd G u) :=
  monotone_nat_of_le_succ fun _ => subset_union_left

lemma mem_nbhd_self (u : V) (r : ℕ) : u ∈ nbhd G u r :=
  nbhd_mono u (Nat.zero_le r) (by simp [nbhd])

lemma mem_nbhd_succ {u a b : V} {r : ℕ} (ha : a ∈ nbhd G u r) (hab : G.Adj a b) :
    b ∈ nbhd G u (r + 1) :=
  mem_union_right _ (mem_biUnion.2 ⟨a, ha, by simpa using hab⟩)

lemma card_nbhd_le {d : ℕ} (hd : ∀ w, deg G w ≤ d) (u : V) (r : ℕ) :
    (nbhd G u r).card ≤ (d + 1) ^ r := by
  induction r with
  | zero => simp [nbhd]
  | succ r ih =>
    calc (nbhd G u (r + 1)).card
        ≤ (nbhd G u r).card + ((nbhd G u r).biUnion (fun w => univ.filter (G.Adj w))).card :=
          card_union_le _ _
      _ ≤ (nbhd G u r).card + (nbhd G u r).card * d := by
          gcongr
          exact card_biUnion_le_card_mul _ _ _ fun w _ => hd w
      _ = (nbhd G u r).card * (d + 1) := by ring
      _ ≤ (d + 1) ^ r * (d + 1) := by gcongr
      _ = (d + 1) ^ (r + 1) := by ring

/-- For `u ∈ S`, the sets `S ∩ nbhd u r` stabilise before `r` reaches `|S|`. -/
lemma exists_closed (S : Finset V) {u : V} (hu : u ∈ S) :
    ∃ r, r < S.card ∧ ∀ a ∈ S ∩ nbhd G u r, ∀ b ∈ S, G.Adj a b → b ∈ nbhd G u r := by
  by_contra hcon
  push Not at hcon
  have key : ∀ r, r ≤ S.card → r + 1 ≤ (S ∩ nbhd G u r).card := by
    intro r
    induction r with
    | zero =>
      intro _
      have : u ∈ S ∩ nbhd G u 0 := mem_inter.2 ⟨hu, mem_nbhd_self u 0⟩
      exact card_pos.2 ⟨u, this⟩
    | succ r ih =>
      intro hr
      obtain ⟨a, ha, b, hb, hab, hbn⟩ := hcon r (by omega)
      have hss : S ∩ nbhd G u r ⊂ S ∩ nbhd G u (r + 1) := by
        refine Finset.ssubset_iff_subset_ne.2 ⟨inter_subset_inter_left (nbhd_mono u (Nat.le_succ r)),
          fun h => ?_⟩
        have : b ∈ S ∩ nbhd G u (r + 1) :=
          mem_inter.2 ⟨hb, mem_nbhd_succ (mem_inter.1 ha).2 hab⟩
        rw [← h] at this
        exact hbn (mem_inter.1 this).2
      have := card_lt_card hss
      have := ih (by omega)
      omega
  have h1 := key S.card le_rfl
  have h2 : (S ∩ nbhd G u S.card).card ≤ S.card := card_le_card inter_subset_left
  omega

/-- `G` with the edge `uv` added. -/
def addEdge (G : SimpleGraph V) (u v : V) : SimpleGraph V :=
  G ⊔ SimpleGraph.fromRel (fun a b => a = u ∧ b = v)

omit [Fintype V] [DecidableEq V] in
lemma addEdge_adj {u v a b : V} :
    (addEdge G u v).Adj a b ↔ G.Adj a b ∨ (a ≠ b ∧ ((a = u ∧ b = v) ∨ (b = u ∧ a = v))) := by
  simp [addEdge]

omit [Fintype V] [DecidableEq V] in
lemma filter_addEdge_of_ne {u v w : V} (S : Finset V) (hwu : w ≠ u) (hwv : w ≠ v) :
    S.filter ((addEdge G u v).Adj w) = S.filter (G.Adj w) := by
  ext b
  simp only [mem_filter, addEdge_adj]
  constructor
  · rintro ⟨hb, h | ⟨-, ⟨h1, -⟩ | ⟨-, h2⟩⟩⟩
    · exact ⟨hb, h⟩
    · exact absurd h1 hwu
    · exact absurd h2 hwv
  · rintro ⟨hb, h⟩
    exact ⟨hb, Or.inl h⟩

omit [Fintype V] in
lemma filter_addEdge_subset_left {u v : V} (S : Finset V) (huv : u ≠ v) :
    S.filter ((addEdge G u v).Adj u) ⊆ insert v (S.filter (G.Adj u)) := by
  intro b hb
  simp only [mem_filter, addEdge_adj] at hb
  simp only [mem_insert, mem_filter]
  rcases hb with ⟨hb, h | ⟨-, ⟨-, h1⟩ | ⟨-, h2⟩⟩⟩
  · exact Or.inr ⟨hb, h⟩
  · exact Or.inl h1
  · exact absurd h2 huv

omit [Fintype V] in
lemma filter_addEdge_subset_right {u v : V} (S : Finset V) (huv : u ≠ v) :
    S.filter ((addEdge G u v).Adj v) ⊆ insert u (S.filter (G.Adj v)) := by
  intro b hb
  simp only [mem_filter, addEdge_adj] at hb
  simp only [mem_insert, mem_filter]
  rcases hb with ⟨hb, h | ⟨-, ⟨h1, -⟩ | ⟨h2, -⟩⟩⟩
  · exact Or.inr ⟨hb, h⟩
  · exact absurd h1.symm huv
  · exact Or.inl h2

/-- Adding an edge `uv` with `v` far from `u` keeps the graph `g`-sparse. -/
lemma sparse_addEdge {g : ℕ} (hG : Sparse G g) {u v : V} (huv : u ≠ v)
    (hv : v ∉ nbhd G u g) : Sparse (addEdge G u v) g := by
  intro S hS hcard
  by_contra hcon
  push Not at hcon
  by_cases huS : u ∈ S
  · obtain ⟨r, hr, hcl⟩ := exists_closed (G := G) S huS
    set T := S ∩ nbhd G u r with hTdef
    have hTS : T ⊆ S := inter_subset_left
    have hvT : v ∉ T := fun h => hv (nbhd_mono u (by omega) (mem_inter.1 h).2)
    have huT : u ∈ T := mem_inter.2 ⟨huS, mem_nbhd_self u r⟩
    have key : ∀ t ∈ T, innerDeg G T t = innerDeg G S t := by
      intro t ht
      unfold innerDeg
      congr 1
      ext b
      simp only [mem_filter]
      constructor
      · rintro ⟨hb, h⟩; exact ⟨hTS hb, h⟩
      · rintro ⟨hb, h⟩; exact ⟨mem_inter.2 ⟨hb, hcl t ht b hb h⟩, h⟩
    refine no_bad_set hG T.card T rfl ((card_le_card hTS).trans hcard) u huT ?_ ?_
    · intro t ht htu
      have htv : t ≠ v := fun h => hvT (h ▸ ht)
      rw [key t ht]
      have := hcon t (hTS ht)
      unfold innerDeg at this ⊢
      rw [filter_addEdge_of_ne S htu htv] at this
      omega
    · rw [key u huT]
      have h1 := hcon u huS
      have h2 := card_le_card (filter_addEdge_subset_left (G := G) S huv)
      have h3 := card_insert_le v (S.filter (G.Adj u))
      unfold innerDeg at h1 ⊢
      omega
  · obtain ⟨w, hw, hw1⟩ := hG S hS hcard
    have hwu : w ≠ u := fun h => huS (h ▸ hw)
    have : innerDeg (addEdge G u v) S w = innerDeg G S w := by
      unfold innerDeg
      congr 1
      ext b
      simp only [mem_filter, addEdge_adj]
      constructor
      · rintro ⟨hb, h | ⟨-, ⟨h1, -⟩ | ⟨h2, -⟩⟩⟩
        · exact ⟨hb, h⟩
        · exact absurd h1 hwu
        · exact absurd (h2 ▸ hb) huS
      · rintro ⟨hb, h⟩
        exact ⟨hb, Or.inl h⟩
    have := hcon w hw
    omega

lemma deg_addEdge_le {d : ℕ} {u v : V} (huv : u ≠ v) (hd : ∀ w, deg G w ≤ d)
    (hu : deg G u < d) (hv : deg G v < d) (w : V) : deg (addEdge G u v) w ≤ d := by
  unfold deg at *
  by_cases hwu : w = u
  · subst hwu
    have := card_le_card (filter_addEdge_subset_left (G := G) univ huv)
    have := card_insert_le v (univ.filter (G.Adj w))
    omega
  by_cases hwv : w = v
  · subst hwv
    have := card_le_card (filter_addEdge_subset_right (G := G) univ huv)
    have := card_insert_le u (univ.filter (G.Adj w))
    omega
  rw [filter_addEdge_of_ne univ hwu hwv]
  exact hd w

omit [Fintype V] [DecidableEq V] in
lemma sparse_bot (g : ℕ) : Sparse (⊥ : SimpleGraph V) g := by
  intro S hS _
  obtain ⟨w, hw⟩ := hS
  exact ⟨w, hw, by simp [innerDeg]⟩

/-- The main construction: a `g`-sparse graph whose degree sum is at least
`d · (|V| - (d + 1) ^ g)`. -/
lemma exists_sparse (d g : ℕ) (hg : 1 ≤ g) :
    ∃ G : SimpleGraph V, Sparse G g ∧ d * (Fintype.card V - (d + 1) ^ g) ≤ ∑ w, deg G w := by
  let F : Finset (SimpleGraph V) := univ.filter (fun G => Sparse G g ∧ ∀ w, deg G w ≤ d)
  have hbot : (⊥ : SimpleGraph V) ∈ F := by
    simp only [F, mem_filter, mem_univ, true_and]
    exact ⟨sparse_bot g, fun w => by simp [deg]⟩
  obtain ⟨G, hGF, hmax⟩ := exists_max_image F (fun G => G.edgeFinset.card) ⟨⊥, hbot⟩
  simp only [F, mem_filter, mem_univ, true_and] at hGF hmax
  obtain ⟨hGs, hGd⟩ := hGF
  refine ⟨G, hGs, ?_⟩
  set Def := univ.filter (fun w => deg G w < d) with hDef
  -- All deficient vertices lie in one ball.
  have hDefcard : Def.card ≤ (d + 1) ^ g := by
    rcases Def.eq_empty_or_nonempty with h | ⟨u, hu⟩
    · rw [h]; simp
    have hsub : Def ⊆ nbhd G u g := by
      intro w hw
      by_cases hwu : u = w
      · subst hwu; exact mem_nbhd_self u g
      by_cases hadj : G.Adj u w
      · exact nbhd_mono u hg (mem_nbhd_succ (mem_nbhd_self u 0) hadj)
      by_contra hfar
      have hlt : G < addEdge G u w := by
        refine lt_of_le_of_ne le_sup_left fun h => hadj ?_
        have : (addEdge G u w).Adj u w := addEdge_adj.2 (Or.inr ⟨hwu, Or.inl ⟨rfl, rfl⟩⟩)
        rwa [← h] at this
      have hmx := hmax (addEdge G u w) ⟨sparse_addEdge hGs hwu hfar,
        deg_addEdge_le hwu hGd (mem_filter.1 hu).2 (mem_filter.1 hw).2⟩
      have := card_lt_card (edgeFinset_ssubset_edgeFinset.2 hlt)
      omega
    exact (card_le_card hsub).trans (card_nbhd_le hGd u g)
  calc d * (Fintype.card V - (d + 1) ^ g)
      ≤ d * (Fintype.card V - Def.card) := by gcongr
    _ = d * (univ \ Def).card := by rw [card_sdiff_of_subset (subset_univ _), card_univ]
    _ = ∑ w ∈ univ \ Def, d := by rw [sum_const, smul_eq_mul, mul_comm]
    _ ≤ ∑ w ∈ univ \ Def, deg G w := by
        apply sum_le_sum
        intro w hw
        simp only [Def, mem_sdiff, mem_univ, mem_filter, true_and, not_lt] at hw
        exact hw
    _ ≤ ∑ w, deg G w := sum_le_sum_of_subset (subset_univ _)

omit [DecidableEq V] in
lemma sum_deg (G : SimpleGraph V) : ∑ w, deg G w = 2 * G.edgeFinset.card := by
  rw [← sum_degrees_eq_twice_card_edges]
  apply Finset.sum_congr rfl
  intro w _
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]
  rfl

/-- In a `g`-sparse graph, a subgraph on `m` vertices, with `1 ≤ m ≤ g`, has fewer than `m`
edges. -/
lemma subgraph_edges_lt {g : ℕ} (hG : Sparse G g) (H : G.Subgraph) {m : ℕ}
    (hm : H.verts.ncard = m) (hm1 : 1 ≤ m) (hmg : m ≤ g) : H.edgeSet.ncard < m := by
  set S := H.verts.toFinset with hS
  have hScard : S.card = m := by rw [← hm, Set.ncard_eq_toFinset_card']
  have hsub : H.edgeSet ⊆ ↑(edgesIn G S) := by
    intro e he
    simp only [edgesIn, coe_filter, mem_edgeFinset, Set.mem_ofPred_eq]
    exact ⟨H.edgeSet_subset he, fun v hv => by
      rw [hS, Set.mem_toFinset]; exact H.mem_verts_of_mem_edge he hv⟩
  have hne : S.Nonempty := card_pos.1 (by omega)
  calc H.edgeSet.ncard ≤ (↑(edgesIn G S) : Set (Sym2 V)).ncard :=
        Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    _ = (edgesIn G S).card := Set.ncard_coe_finset _
    _ < m := card_edgesIn_lt hG m S hScard hne (by omega)

end Sparse

/-! ### Numerics -/

/-- Exponential beats polynomial. -/
lemma exists_large (m K : ℕ) : ∃ k, K ≤ k ∧ 1 ≤ k ∧ 2 * (4 * k + 1) ^ m ≤ 2 ^ k := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt m (r := (2 : ℝ)) one_lt_two
  have hpos : (0 : ℝ) < 1 / (2 * 5 ^ m) := by positivity
  obtain ⟨k, hk⟩ := ((ht.eventually (gt_mem_nhds hpos)).and
    ((Filter.eventually_ge_atTop K).and (Filter.eventually_ge_atTop 1))).exists
  obtain ⟨hk1, hkK, hk0⟩ := hk
  refine ⟨k, hkK, hk0, ?_⟩
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk0
  rw [div_lt_iff₀ h2k] at hk1
  have h5 : ((4 * k + 1 : ℕ) : ℝ) ^ m ≤ 5 ^ m * (k : ℝ) ^ m := by
    rw [← mul_pow]
    gcongr
    push_cast
    linarith
  have : (2 * (4 * k + 1) ^ m : ℕ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    push_cast at h5 ⊢
    have h5m : (0 : ℝ) < 5 ^ m := by positivity
    calc 2 * (4 * (k : ℝ) + 1) ^ m ≤ 2 * (5 ^ m * (k : ℝ) ^ m) := by linarith
      _ ≤ 2 * (5 ^ m * (1 / (2 * 5 ^ m) * 2 ^ k)) := by gcongr
      _ = 2 ^ k := by field_simp
  exact_mod_cast this

/-- Choose `m` with `m < c · m · log m`. -/
lemma exists_m {c : ℝ} (hc : 0 < c) : ∃ m : ℕ, 1 ≤ m ∧ (m : ℝ) < c * m * Real.log m := by
  refine ⟨⌈Real.exp (1 / c)⌉₊ + 1, by omega, ?_⟩
  set m : ℕ := ⌈Real.exp (1 / c)⌉₊ + 1
  have hm : Real.exp (1 / c) < m := by
    have := Nat.le_ceil (Real.exp (1 / c))
    simp only [m]; push_cast; linarith
  have hmpos : (0 : ℝ) < m := (Real.exp_pos _).trans hm
  have hlog : 1 / c < Real.log m := (Real.lt_log_iff_exp_lt hmpos).2 hm
  have : 1 < c * Real.log m := by
    rw [div_lt_iff₀ hc] at hlog; linarith
  nlinarith

open Filter Real SimpleGraph

/-! ## The Formal Conjectures statement -/

open scoped Classical in
theorem erdos_803 :
    ¬ ∃ (D c : ℝ), 0 < c ∧ ∀ m ≥ 1, ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
      (n : ℝ) * log n ≤ G.edgeSet.ncard →
        ∃ H : G.Subgraph, H.verts.ncard = m ∧ IsBalanced H.coe D ∧
          c * m * log m ≤ H.edgeSet.ncard := by
  rintro ⟨D, c, hc, h⟩
  obtain ⟨m, hm1, hmc⟩ := exists_m hc
  obtain ⟨K, hK⟩ := eventually_atTop.1 (h m hm1)
  obtain ⟨k, hKk, hk1, hk⟩ := exists_large m K
  obtain ⟨G, hGs, hGd⟩ := exists_sparse (V := Fin (2 ^ k)) (4 * k) m hm1
  rw [Fintype.card_fin, sum_deg] at hGd
  -- `G` has at least `k · 2^k` edges.
  have hE : k * 2 ^ k ≤ G.edgeFinset.card := by
    have h1 : 2 ^ k ≤ 2 * (2 ^ k - (4 * k + 1) ^ m) := by omega
    nlinarith
  have hN : K ≤ 2 ^ k := hKk.trans (Nat.lt_two_pow_self).le
  obtain ⟨H, hHv, -, hHe⟩ := hK (2 ^ k) hN G (by
    rw [← coe_edgeFinset, Set.ncard_coe_finset]
    have hlog : log ((2 ^ k : ℕ) : ℝ) ≤ k := by
      push_cast
      rw [Real.log_pow]
      have := Real.log_le_sub_one_of_pos (x := 2) two_pos
      have : (0 : ℝ) ≤ k := by positivity
      nlinarith
    have hE' : ((k * 2 ^ k : ℕ) : ℝ) ≤ G.edgeFinset.card := by exact_mod_cast hE
    push_cast at hE' hlog ⊢
    have : (0 : ℝ) ≤ 2 ^ k := by positivity
    nlinarith)
  have hlt := subgraph_edges_lt hGs H hHv hm1 le_rfl
  have : (H.edgeSet.ncard : ℝ) < m := by exact_mod_cast hlt
  linarith

end Erdos803

#print axioms Erdos803.erdos_803
