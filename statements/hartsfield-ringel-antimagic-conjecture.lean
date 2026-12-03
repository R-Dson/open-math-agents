import Mathlib

/-!
# Hartsfield–Ringel antimagic graph conjecture

Source: https://arxiv.org/abs/2603.02956 (Beaudoire, Bentz and Picouleau, 2026,
which state the conjecture as open; the conjecture is due to Hartsfield and
Ringel, *Pearls in Graph Theory*, 1990)
Credit: @R-Dson

Conjecture: every connected graph other than K2 is antimagic, where a graph
with m edges is antimagic if its edges can be labelled bijectively with
1, ..., m so that the vertex sums (the sum of the labels of the edges
incident to a vertex) are pairwise distinct.

Reading decisions (finite simple graphs, as in the source):
- `G : SimpleGraph V` with `[Fintype V] [DecidableEq V]`;
  `m := G.edgeFinset.card`.
- "connected" = `G.Connected`.
- "other than K2" is read as `Fintype.card V != 2`: for a connected simple
  graph, being isomorphic to K2 is equivalent to having exactly two vertices
  (connectedness forces the unique edge between the two vertices, and
  simplicity forbids any further one). The one-vertex graph is kept in the
  hypothesis; it is antimagic vacuously (no edges, so the labelling is the
  empty bijection and there is a single vertex sum).
- A labelling is a function `f : Sym2 V -> Nat` on the type of unordered
  pairs; "labelled bijectively with 1, ..., m" means
  `Set.BijOn f G.edgeSet (Set.Icc 1 m)`, i.e. `f` maps the edge set
  bijectively onto exactly `{1, ..., m}` (every label used once).
- The vertex sum at `v` is the sum of `f` over the edges incident to `v`,
  i.e. over `G.edgeFinset.filter (fun e => v ∈ e)` (the Finset version of
  `G.incidenceSet v`).
-/

namespace OMA.S_hartsfield_ringel_antimagic_conjecture

/-- The vertex sum of a labelling `f` at `v`: the sum of the labels of the
  edges of `G` incident to `v`. -/
def vertexSum {V : Type*} [DecidableEq V] (G : SimpleGraph V) (f : Sym2 V → ℕ) (v : V)
    [Fintype G.edgeSet] : ℕ :=
  (G.edgeFinset.filter (fun e => v ∈ e)).sum (fun e => f e)

/-- `f` is an antimagic labelling of `G`: a bijection from the edge set of
  `G` onto `{1, ..., m}` (where `m` is the number of edges) under which the
  vertex sums at all vertices are pairwise distinct. -/
def IsAntimagicLabelling {V : Type*} [DecidableEq V] (G : SimpleGraph V) (f : Sym2 V → ℕ)
    [Fintype G.edgeSet] : Prop :=
  Set.BijOn f G.edgeSet (Set.Icc 1 (G.edgeFinset.card)) ∧
  Function.Injective (fun v : V => vertexSum G f v)

/-- Hartsfield–Ringel antimagic conjecture: every connected graph other than
  K2 is antimagic. -/
theorem main :
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [Fintype G.edgeSet],
      G.Connected → Fintype.card V ≠ 2 → ∃ f : Sym2 V → ℕ, IsAntimagicLabelling G f := by
  sorry

end OMA.S_hartsfield_ringel_antimagic_conjecture
