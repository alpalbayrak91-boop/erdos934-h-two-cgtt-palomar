module

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Set.Card
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Zify
public import Mathlib.Tactic.Positivity

/-!
# Erdős Problem 934, the case $t = 2$ (Chung–Gyárfás–Tuza–Trotter 1990)

$h_t(d)$ is the least $m$ such that every graph with maximum degree at most $d$ and at least $m$
edges contains two edges at distance at least $t$. For $t = 2$ this asks for an induced $2K_2$.
Erdős and Nešetřil, and independently Bermond, Bond, Paoli and Peyrat, conjectured that
$h_2(d) \le \tfrac54 d^2 + 1$ with equality for even $d$; Chung, Gyárfás, Tuza and Trotter proved it.

The definitions and the statement are copied verbatim from
`FormalConjectures/ErdosProblems/934.lean` in `google-deepmind/formal-conjectures`
(commit `8d74a57aadafa82413b97f04af34c2b363427eef`), where the statement is tagged
`research solved`.

*Reference:* F. R. K. Chung, A. Gyárfás, Z. Tuza and W. T. Trotter, *The maximum number of edges
in $2K_2$-free graphs of bounded degree*, Discrete Math. **81** (1990), 129–135.
-/

@[expose] public section

open SimpleGraph Finset

namespace Erdos934

/-- The graph `G` has two edges at distance at least `t`: there are edges `uv` and `wx` of `G`
such that every vertex of `{u, v}` is at extended graph distance at least `t` from every vertex of
`{w, x}`. For `t = 2` this means an induced `2K₂`. -/
def HasFarEdges {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ u v w x : V, G.Adj u v ∧ G.Adj w x ∧
    ∀ a ∈ ({u, v} : Set V), ∀ b ∈ ({w, x} : Set V), (t : ℕ∞) ≤ G.edist a b

/-- `h t d` is $h_t(d)$: the least `m` such that every graph on `Fin n` with maximum degree at
most `d` and at least `m` edges has two edges at distance at least `t`. -/
noncomputable def h (t d : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t}

/-- **Chung–Gyárfás–Tuza–Trotter (1990).** $h_2(d) \le \tfrac54 d^2 + 1$ for every $d$, with
equality for every even $d$. -/
theorem erdos_934.variants.h_two :
    (∀ d : ℕ, 4 * h 2 d ≤ 5 * d ^ 2 + 4) ∧
      ∀ d : ℕ, Even d → 4 * h 2 d = 5 * d ^ 2 + 4 := by
  sorry

end Erdos934
