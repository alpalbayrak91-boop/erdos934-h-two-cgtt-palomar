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

@[expose] public section

open SimpleGraph Finset

namespace Erdos934

def HasFarEdges {V : Type*} (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ u v w x : V, G.Adj u v ∧ G.Adj w x ∧
    ∀ a ∈ ({u, v} : Set V), ∀ b ∈ ({w, x} : Set V), (t : ℕ∞) ≤ G.edist a b

noncomputable def h (t d : ℕ) : ℕ :=
  sInf {m : ℕ | ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t}

theorem h_le {t d m : ℕ}
    (hm : ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
      (∀ v, (G.neighborSet v).ncard ≤ d) → m ≤ G.edgeSet.ncard → HasFarEdges G t) :
    h t d ≤ m := by
  unfold h
  exact Nat.sInf_le hm

/-! ### Part 1: 2K2-freeness and edist ≥ 2 -/

private def Is2K2Free {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ u v w x : V, G.Adj u v → G.Adj w x →
    u = w ∨ u = x ∨ v = w ∨ v = x ∨
    G.Adj u w ∨ G.Adj u x ∨ G.Adj v w ∨ G.Adj v x

private lemma two_le_edist_iff {V : Type*} (G : SimpleGraph V) (a b : V) :
    ((2 : ℕ) : ℕ∞) ≤ G.edist a b ↔ a ≠ b ∧ ¬ G.Adj a b := by
  constructor
  · intro hle
    refine ⟨?_, ?_⟩
    · rintro rfl
      rw [G.edist_self] at hle
      exact absurd hle (by decide)
    · intro hadj
      have h1 : G.edist a b ≤ 1 := by
        have := G.edist_le (Walk.cons hadj Walk.nil)
        simpa using this
      have h2 : ((2 : ℕ) : ℕ∞) ≤ 1 := le_trans hle h1
      exact absurd h2 (by decide)
  · rintro ⟨hne, hnadj⟩
    by_contra hlt
    push Not at hlt
    have hne_top : G.edist a b ≠ ⊤ := ne_top_of_lt hlt
    obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne_top
    have hlen : p.length < 2 := by
      have : (p.length : ℕ∞) < ((2 : ℕ) : ℕ∞) := by simpa [hp] using hlt
      exact_mod_cast this
    cases p with
    | nil => exact hne rfl
    | cons hadj p' =>
      cases p' with
      | nil => exact hnadj hadj
      | cons _ _ => simp at hlen

private lemma is2K2Free_iff_not_hasFarEdges {V : Type*} (G : SimpleGraph V) :
    Is2K2Free G ↔ ¬ HasFarEdges G 2 := by
  unfold Is2K2Free HasFarEdges
  constructor
  · intro hfree ⟨u, v, w, x, huv, hwx, hdist⟩
    have h1 : u ≠ w ∧ ¬ G.Adj u w := (two_le_edist_iff G u w).mp (hdist u (by simp) w (by simp))
    have h2 : u ≠ x ∧ ¬ G.Adj u x := (two_le_edist_iff G u x).mp (hdist u (by simp) x (by simp))
    have h3 : v ≠ w ∧ ¬ G.Adj v w := (two_le_edist_iff G v w).mp (hdist v (by simp) w (by simp))
    have h4 : v ≠ x ∧ ¬ G.Adj v x := (two_le_edist_iff G v x).mp (hdist v (by simp) x (by simp))
    rcases hfree u v w x huv hwx with rfl | rfl | rfl | rfl | h | h | h | h
    · exact h1.1 rfl
    · exact h2.1 rfl
    · exact h3.1 rfl
    · exact h4.1 rfl
    · exact h1.2 h
    · exact h2.2 h
    · exact h3.2 h
    · exact h4.2 h
  · intro hnot u v w x huv hwx
    by_contra hnone
    push Not at hnone
    rcases hnone with ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
    apply hnot
    refine ⟨u, v, w, x, huv, hwx, ?_⟩
    intro a ha b hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rw [ha, hb, two_le_edist_iff]
    · exact ⟨h1, h5⟩
    · exact ⟨h2, h6⟩
    · exact ⟨h3, h7⟩
    · exact ⟨h4, h8⟩

/-! ### Part 2: Lower bound via C5 blowup -/

private def fin5Adj (a b : Fin 5) : Prop := a + 1 = b ∨ b + 1 = a

private instance : DecidableRel fin5Adj := fun a b =>
  inferInstanceAs (Decidable (a + 1 = b ∨ b + 1 = a))

private lemma fin5Adj_symm : ∀ a b : Fin 5, fin5Adj a b → fin5Adj b a := by decide
private lemma fin5Adj_irrefl : ∀ a : Fin 5, ¬ fin5Adj a a := by decide
private lemma fin5_2k2_aux : ∀ a b c d : Fin 5, fin5Adj a b → fin5Adj c d →
    a = c ∨ a = d ∨ b = c ∨ b = d ∨
    fin5Adj a c ∨ fin5Adj a d ∨ fin5Adj b c ∨ fin5Adj b d := by decide
private lemma fin5_add1_ne_sub1 : ∀ a : Fin 5, a + 1 ≠ a - 1 := by decide
private lemma fin5_nonadj_cases : ∀ i j : Fin 5, ¬ fin5Adj i j → i = j ∨ i + 2 = j ∨ j + 2 = i := by decide
private lemma fin5_ne_exists_adj : ∀ i j : Fin 5, i ≠ j → ∃ k : Fin 5, fin5Adj i k ∧ ¬ fin5Adj j k := by decide
private lemma fin5_not_adj_add2 : ∀ i : Fin 5, ¬ fin5Adj i (i + 2) := by decide
private lemma fin5_not_adj_add3 : ∀ i : Fin 5, ¬ fin5Adj i (i + 3) := by decide
private lemma fin5_ne_add2 : ∀ i : Fin 5, i ≠ i + 2 := by decide
private lemma fin5_ne_add3 : ∀ i : Fin 5, i ≠ i + 3 := by decide
private lemma fin5_add2_add1 : ∀ i : Fin 5, (i + 2) + 1 = i + 3 := by decide
private lemma fin5_add1_add1 : ∀ i : Fin 5, (i + 1) + 1 = i + 2 := by decide
private lemma fin5_sub1_sub1 : ∀ i : Fin 5, (i - 1) - 1 = i + 3 := by decide

private lemma fin5Adj_iff_eq_add_or_sub : ∀ a b : Fin 5,
    fin5Adj a b ↔ b = a + 1 ∨ b = a - 1 := by decide

private def mod5Fin {k : ℕ} (u : Fin (5 * k)) : Fin 5 :=
  ⟨u.val % 5, Nat.mod_lt _ (by omega)⟩

private def c5Blowup (k : ℕ) : SimpleGraph (Fin (5 * k)) where
  Adj u v := fin5Adj (mod5Fin u) (mod5Fin v)
  symm := ⟨fun _ _ h => fin5Adj_symm _ _ h⟩
  loopless := ⟨fun _ h => fin5Adj_irrefl _ h⟩

private instance (k : ℕ) : DecidableRel (c5Blowup k).Adj :=
  fun u v => inferInstanceAs (Decidable (fin5Adj (mod5Fin u) (mod5Fin v)))

private lemma c5Blowup_is2K2Free (k : ℕ) : Is2K2Free (c5Blowup k) := by
  intro u v w x huv hwx
  rcases fin5_2k2_aux (mod5Fin u) (mod5Fin v) (mod5Fin w) (mod5Fin x) huv hwx with
    h | h | h | h | h | h | h | h
  · -- mod5Fin u = mod5Fin w => G.Adj u x since mod5Fin w is adj to mod5Fin x
    right; right; right; right; right; left
    change fin5Adj (mod5Fin u) (mod5Fin x)
    rw [h]; exact hwx
  · right; right; right; right; left
    change fin5Adj (mod5Fin u) (mod5Fin w)
    rw [h]; exact fin5Adj_symm _ _ hwx
  · right; right; right; right; right; right; right
    change fin5Adj (mod5Fin v) (mod5Fin x)
    rw [h]; exact hwx
  · right; right; right; right; right; right; left
    change fin5Adj (mod5Fin v) (mod5Fin w)
    rw [h]; exact fin5Adj_symm _ _ hwx
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

private lemma card_mod5_eq (k : ℕ) (r : Fin 5) :
    (Finset.univ.filter (fun u : Fin (5 * k) => mod5Fin u = r)).card = k := by
  calc (Finset.univ.filter (fun u : Fin (5 * k) => mod5Fin u = r)).card
      = (Finset.univ : Finset (Fin k)).card := by
        symm
        refine Finset.card_bij (fun (i : Fin k) _ => (⟨5 * i.val + r.val, by omega⟩ : Fin (5 * k))) ?_ ?_ ?_
        · intro i _
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mod5Fin, Fin.ext_iff]
          omega
        · intro i _ j _ hij
          rw [Fin.ext_iff] at hij; dsimp at hij
          exact Fin.ext (by omega)
        · intro u hu
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, mod5Fin, Fin.ext_iff] at hu
          refine ⟨⟨u.val / 5, by omega⟩, Finset.mem_univ _, ?_⟩
          exact Fin.ext (by dsimp; omega)
    _ = k := by simp

private lemma c5Blowup_degree (k : ℕ) (u : Fin (5 * k)) :
    (c5Blowup k).degree u = 2 * k := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (c5Blowup k).neighborFinset u =
      Finset.univ.filter (fun v : Fin (5 * k) => mod5Fin v = mod5Fin u + 1) ∪
      Finset.univ.filter (fun v : Fin (5 * k) => mod5Fin v = mod5Fin u - 1) := by
    ext v
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact fin5Adj_iff_eq_add_or_sub (mod5Fin u) (mod5Fin v)
  rw [hset, Finset.card_union_of_disjoint]
  · rw [card_mod5_eq, card_mod5_eq]; omega
  · rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
    exact fin5_add1_ne_sub1 (mod5Fin u) (hv1.symm.trans hv2)

private lemma c5Blowup_edge_card (k : ℕ) :
    (c5Blowup k).edgeFinset.card = 5 * k ^ 2 := by
  have hsum := SimpleGraph.sum_degrees_eq_twice_card_edges (c5Blowup k)
  simp only [c5Blowup_degree, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  have h2 : 2 * (c5Blowup k).edgeFinset.card = 2 * (5 * k ^ 2) := by
    linarith [show (5 * k) * (2 * k) = 2 * (5 * k ^ 2) by ring]
  omega

/-! ### Part 3: Bipartite domination (Theorem 1) -/

private lemma bipartite_dom_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hfree : Is2K2Free G)
    (A B : Finset V) (hdisj : Disjoint A B)
    (hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB_ind : ∀ x ∈ B, ∀ y ∈ B, ¬ G.Adj x y) :
    ∃ S ⊆ B, (S = ∅ ∨ ∃ a ∈ A, S = G.neighborFinset a ∩ B) ∧
      ∀ x ∈ A, ∀ y ∈ B, G.Adj x y → y ∈ S := by
  by_cases hA : A.Nonempty
  · obtain ⟨a, haA, hmax⟩ := Finset.exists_max_image A (fun x => (G.neighborFinset x ∩ B).card) hA
    refine ⟨G.neighborFinset a ∩ B, Finset.inter_subset_right, Or.inr ⟨a, haA, rfl⟩, ?_⟩
    intro x hxA y hyB hxy
    by_contra hy_not
    have hsub : G.neighborFinset a ∩ B ⊆ G.neighborFinset x ∩ B := by
      intro b hb
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hb ⊢
      refine ⟨?_, hb.2⟩
      rcases hfree a b x y hb.1 hxy with h | h | h | h | h | h | h | h
      · exact absurd (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G a y).mpr (h ▸ hxy), hyB⟩) hy_not
      · exact absurd (h ▸ haA) (Finset.disjoint_right.mp hdisj hyB)
      · exact absurd (h ▸ hxA) (Finset.disjoint_right.mp hdisj hb.2)
      · exact absurd (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G a y).mpr (h ▸ hb.1), hyB⟩) hy_not
      · exact absurd h (hA_ind a haA x hxA)
      · exact absurd (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G a y).mpr h, hyB⟩) hy_not
      · exact SimpleGraph.Adj.symm h
      · exact absurd h (hB_ind b hb.2 y hyB)
    have hlt : (G.neighborFinset a ∩ B).card < (G.neighborFinset x ∩ B).card := by
      refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩)
      intro heq
      have : y ∈ G.neighborFinset a ∩ B := heq ▸ Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G x y).mpr hxy, hyB⟩
      exact hy_not this
    exact absurd (hmax x hxA) (not_le_of_gt hlt)
  · refine ⟨∅, Finset.empty_subset B, Or.inl rfl, fun x hx => absurd ⟨x, hx⟩ hA⟩

private lemma card_edges_le_of_bipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hfree : Is2K2Free G) (hdeg : ∀ v, G.degree v ≤ d)
    (A : Finset V)
    (hA_ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hB_ind : ∀ x ∈ Finset.univ \ A, ∀ y ∈ Finset.univ \ A, ¬ G.Adj x y) :
    G.edgeFinset.card ≤ d ^ 2 := by
  set B := Finset.univ \ A
  have hdisj : Disjoint A B := Finset.disjoint_sdiff
  obtain ⟨S, hSB, hSspec, hScov⟩ := bipartite_dom_subset G hfree A B hdisj hA_ind hB_ind
  have hScard : S.card ≤ d := by
    rcases hSspec with rfl | ⟨a, _, rfl⟩
    · simp
    · calc (G.neighborFinset a ∩ B).card
          ≤ (G.neighborFinset a).card := Finset.card_le_card Finset.inter_subset_left
        _ = G.degree a := SimpleGraph.card_neighborFinset_eq_degree G a
        _ ≤ d := hdeg a
  have hsum_deg := SimpleGraph.sum_degrees_eq_twice_card_edges G
  have hpart : ∑ v : V, G.degree v = ∑ v ∈ A, G.degree v + ∑ v ∈ B, G.degree v := by
    rw [← Finset.sum_union hdisj]
    congr 1; ext v; simp [B]
  have hA_eq_B : ∑ v ∈ A, G.degree v = ∑ v ∈ B, G.degree v := by
    have h1 : ∀ v ∈ A, G.degree v = (G.neighborFinset v ∩ B).card := by
      intro v hv
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext w
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, B, Finset.mem_sdiff,
        Finset.mem_univ, true_and, iff_self_and]
      intro hadj hwA
      exact hA_ind v hv w hwA hadj
    have h2 : ∀ v ∈ B, G.degree v = (G.neighborFinset v ∩ A).card := by
      intro v hv
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      congr 1; ext w
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, iff_self_and]
      intro hadj
      by_contra hwA
      exact hB_ind v hv w (by simp [B, hwA]) hadj
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
    -- Direct double counting via Finset.sum_comm
    have hdc : ∑ v ∈ A, ∑ w ∈ B, (if G.Adj v w then 1 else 0) =
        ∑ w ∈ B, ∑ v ∈ A, (if G.Adj w v then 1 else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
      simp [G.adj_comm]
    have hL : ∀ v ∈ A, (G.neighborFinset v ∩ B).card = ∑ w ∈ B, (if G.Adj v w then 1 else 0) := by
      intro v _
      rw [← Finset.card_filter]
      congr 1; ext w
      simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_comm]
    have hR : ∀ w ∈ B, (G.neighborFinset w ∩ A).card = ∑ v ∈ A, (if G.Adj w v then 1 else 0) := by
      intro w _
      rw [← Finset.card_filter]
      congr 1; ext v
      simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_comm]
    -- Rewrite cleanly from the start
    clear h1 h2
    calc ∑ v ∈ A, (G.neighborFinset v ∩ B).card
        = ∑ v ∈ A, ∑ w ∈ B, (if G.Adj v w then 1 else 0) := Finset.sum_congr rfl hL
      _ = ∑ w ∈ B, ∑ v ∈ A, (if G.Adj w v then 1 else 0) := hdc
      _ = ∑ w ∈ B, (G.neighborFinset w ∩ A).card := (Finset.sum_congr rfl hR).symm
  have hB_le : ∑ v ∈ B, G.degree v ≤ d ^ 2 := by
    have hzero : ∀ v ∈ B \ S, G.degree v = 0 := by
      intro v hv
      simp only [Finset.mem_sdiff] at hv
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hwA : w ∈ A := by
        by_contra hwA
        exact hB_ind v hv.1 w (by simp [B, hwA]) hw
      exact hv.2 (hScov w hwA v hv.1 (SimpleGraph.Adj.symm hw))
    have hsplit : ∑ v ∈ B, G.degree v = ∑ v ∈ S, G.degree v + ∑ v ∈ B \ S, G.degree v :=
      (Finset.sum_sdiff hSB).symm.trans (add_comm _ _)
    rw [hsplit, Finset.sum_eq_zero hzero, add_zero]
    calc ∑ v ∈ S, G.degree v
        ≤ ∑ _v ∈ S, d := Finset.sum_le_sum fun v _ => hdeg v
      _ = S.card * d := by simp
      _ ≤ d * d := Nat.mul_le_mul_right d hScard
      _ = d ^ 2 := by ring
  omega

/-! ### Part 4: Case 2 — Triangle-free, non-bipartite (C5 blowup) -/

private lemma exists_c5_of_triangle_free_nonbipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : Is2K2Free G)
    (htf : ∀ x y z : V, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (hnb : ¬ ∃ A : Finset V,
      (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧
      (∀ x ∈ Finset.univ \ A, ∀ y ∈ Finset.univ \ A, ¬ G.Adj x y)) :
    ∃ c : Fin 5 → V, ∀ i : Fin 5, G.Adj (c i) (c (i + 1)) := by
  have hedge : ∃ a b : V, G.Adj a b := by
    by_contra hno
    push Not at hno
    exact hnb ⟨∅, fun _ _ _ _ => hno _ _, fun _ _ _ _ => hno _ _⟩
  obtain ⟨a, b, hab⟩ := hedge
  set L1 := G.neighborFinset a
  set L2 := G.neighborFinset b
  set R := Finset.univ \ (L1 ∪ L2)
  have hL1_ind : ∀ x ∈ L1, ∀ y ∈ L1, ¬ G.Adj x y := by
    intro x hx y hy hxy
    exact htf a x y (by simpa [L1] using hx) hxy (by simpa [L1] using hy)
  have hL2_ind : ∀ x ∈ L2, ∀ y ∈ L2, ¬ G.Adj x y := by
    intro x hx y hy hxy
    exact htf b x y (by simpa [L2] using hx) hxy (by simpa [L2] using hy)
  have hL12_disj : Disjoint L1 L2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact htf a b x hab (by simpa [L2] using hx2) (by simpa [L1] using hx1)
  have hR_ind : ∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y := by
    intro x hx y hy hxy
    simp only [R, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, SimpleGraph.mem_neighborFinset,
      true_and, not_or, L1, L2] at hx hy
    rcases hfree a b x y hab hxy with rfl | rfl | rfl | rfl | h | h | h | h
    · exact hx.2 (SimpleGraph.Adj.symm hab)
    · exact hy.2 (SimpleGraph.Adj.symm hab)
    · exact hx.1 hab
    · exact hy.1 hab
    · exact hx.1 h
    · exact hy.1 h
    · exact hx.2 h
    · exact hy.2 h
  by_cases hbridge : ∃ r ∈ R, (∃ x ∈ L1, G.Adj r x) ∧ (∃ y ∈ L2, G.Adj r y)
  · obtain ⟨r, _, ⟨x, hxL1, hrx⟩, ⟨y, hyL2, hry⟩⟩ := hbridge
    refine ⟨fun i => match i with | 0 => a | 1 => x | 2 => r | 3 => y | 4 => b, ?_⟩
    intro i
    fin_cases i
    · exact (SimpleGraph.mem_neighborFinset G a x).mp hxL1
    · exact SimpleGraph.Adj.symm hrx
    · exact hry
    · exact SimpleGraph.Adj.symm ((SimpleGraph.mem_neighborFinset G b y).mp hyL2)
    · exact SimpleGraph.Adj.symm hab
  · push Not at hbridge
    set R1 := R.filter (fun r => ∃ x ∈ L1, G.Adj r x)
    set R2 := R \ R1
    exfalso
    apply hnb
    refine ⟨L1 ∪ R2, ?_, ?_⟩
    · intro u hu v hv huv
      simp only [Finset.mem_union] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact hL1_ind u hu v hv huv
      · simp only [R2, R1, Finset.mem_sdiff, Finset.mem_filter, not_and] at hv
        exact hv.2 hv.1 ⟨u, hu, SimpleGraph.Adj.symm huv⟩
      · simp only [R2, R1, Finset.mem_sdiff, Finset.mem_filter, not_and] at hu
        exact hu.2 hu.1 ⟨v, hv, huv⟩
      · exact hR_ind u (Finset.mem_sdiff.mp hu).1 v (Finset.mem_sdiff.mp hv).1 huv
    · intro u hu v hv huv
      have hcomp : Finset.univ \ (L1 ∪ R2) = L2 ∪ R1 := by
        ext z
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and, R2, R1, R,
          Finset.mem_filter]
        by_cases h1 : z ∈ L1 <;> by_cases h2 : z ∈ L2
        · exact absurd h2 (Finset.disjoint_left.mp hL12_disj h1)
        · simp [h1, h2]
        · simp [h1, h2]
        · simp [h1, h2]
      rw [hcomp, Finset.mem_union] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact hL2_ind u hu v hv huv
      · simp only [R1, Finset.mem_filter] at hv
        exact hbridge v hv.1 hv.2 u hu (SimpleGraph.Adj.symm huv)
      · simp only [R1, Finset.mem_filter] at hu
        exact hbridge u hu.1 hu.2 v hv huv
      · exact hR_ind u (Finset.mem_filter.mp hu).1 v (Finset.mem_filter.mp hv).1 huv

private lemma card_edges_le_of_triangle_free_nonbipartite {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hfree : Is2K2Free G) (hdeg : ∀ v, G.degree v ≤ d)
    (hno_iso : ∀ v : V, 0 < G.degree v)
    (htf : ∀ x y z : V, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (hnb : ¬ ∃ A : Finset V,
      (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧
      (∀ x ∈ Finset.univ \ A, ∀ y ∈ Finset.univ \ A, ¬ G.Adj x y)) :
    4 * G.edgeFinset.card ≤ 5 * d ^ 2 := by
  obtain ⟨c, hc⟩ := exists_c5_of_triangle_free_nonbipartite G hfree htf hnb
  have hc_adj : ∀ i j : Fin 5, fin5Adj i j → G.Adj (c i) (c j) := by
    intro i j h
    rcases h with rfl | rfl
    · exact hc i
    · exact SimpleGraph.Adj.symm (hc j)
  have hc_nonadj : ∀ i j : Fin 5, ¬ fin5Adj i j → ¬ G.Adj (c i) (c j) := by
    intro i j hn hadj
    have hcases := fin5_nonadj_cases i j hn
    rcases hcases with rfl | rfl | rfl
    · exact G.ne_of_adj hadj rfl
    · exact htf (c i) (c (i + 1)) (c (i + 2)) (hc i) (by simpa [add_assoc] using hc (i + 1)) hadj
    · exact htf (c j) (c (j + 1)) (c (j + 2)) (hc j) (by simpa [add_assoc] using hc (j + 1)) (SimpleGraph.Adj.symm hadj)
  have hc_inj : Function.Injective c := by
    intro i j hij
    by_contra hne
    obtain ⟨k, hik, hjk⟩ := fin5_ne_exists_adj i j hne
    exact hc_nonadj j k hjk (hij ▸ hc_adj i k hik)
  -- Every vertex v has at least one neighbor on C5
  have hex_nbr : ∀ v : V, ∃ i : Fin 5, G.Adj v (c i) := by
    intro v
    by_contra hnone
    push Not at hnone
    have hpos := hno_iso v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hpos
    obtain ⟨w, hw⟩ := hpos
    rw [SimpleGraph.mem_neighborFinset] at hw
    have hw_cov : ∀ i : Fin 5, G.Adj w (c i) ∨ G.Adj w (c (i + 1)) := by
      intro i
      rcases hfree v w (c i) (c (i + 1)) hw (hc i) with rfl | rfl | h1 | h2 | h | h | h | h
      · exact absurd (hc i) (hnone (i + 1))
      · exact absurd (SimpleGraph.Adj.symm (hc i)) (hnone i)
      · exact Or.inr (h1 ▸ hc i)
      · exact Or.inl (h2 ▸ SimpleGraph.Adj.symm (hc i))
      · exact absurd h (hnone i)
      · exact absurd h (hnone (i + 1))
      · exact Or.inl h
      · exact Or.inr h
    -- w cannot be adjacent to two consecutive vertices on C5
    have hno_consec : ∀ i : Fin 5, ¬ (G.Adj w (c i) ∧ G.Adj w (c (i + 1))) :=
      fun i ⟨h1, h2⟩ => htf w (c i) (c (i + 1)) h1 (hc i) h2
    -- Impossible on Fin 5!
    rcases hw_cov 0 with h0 | h1
    · have h1' : ¬ G.Adj w (c 1) := fun h => hno_consec 0 ⟨h0, h⟩
      have h2 : G.Adj w (c 2) := (hw_cov 1).resolve_left h1'
      have h3' : ¬ G.Adj w (c 3) := fun h => hno_consec 2 ⟨h2, h⟩
      have h4 : G.Adj w (c 4) := (hw_cov 3).resolve_left h3'
      exact hno_consec 4 ⟨h4, h0⟩
    · have h2' : ¬ G.Adj w (c 2) := fun h => hno_consec 1 ⟨h1, h⟩
      have h3 : G.Adj w (c 3) := (hw_cov 2).resolve_left h2'
      have h4' : ¬ G.Adj w (c 4) := fun h => hno_consec 3 ⟨h3, h⟩
      have h0 : G.Adj w (c 0) := (hw_cov 4).resolve_left h4'
      exact hno_consec 0 ⟨h0, h1⟩
  -- Every vertex v is adjacent to c (j - 1) and c (j + 1) for some j : Fin 5
  have hcls_ex : ∀ v : V, ∃ j : Fin 5, G.Adj v (c (j - 1)) ∧ G.Adj v (c (j + 1)) := by
    intro v
    obtain ⟨i, hi⟩ := hex_nbr v
    have h1 : ¬ G.Adj (c i) (c (i + 2)) := hc_nonadj i (i + 2) (fin5_not_adj_add2 i)
    have h2 : ¬ G.Adj (c i) (c (i + 3)) := hc_nonadj i (i + 3) (fin5_not_adj_add3 i)
    have hne2 : c i ≠ c (i + 2) := fun h => absurd (hc_inj h) (fin5_ne_add2 i)
    have hne3 : c i ≠ c (i + 3) := fun h => absurd (hc_inj h) (fin5_ne_add3 i)
    have h23 : G.Adj (c (i + 2)) (c (i + 3)) := by
      have := fin5_add2_add1 i
      rw [← this]; exact hc (i + 2)
    rcases hfree v (c i) (c (i + 2)) (c (i + 3)) hi h23 with
      rfl | rfl | h | h | h | h | h | h
    · exact absurd hi (fun h => h1 (SimpleGraph.Adj.symm h))
    · exact absurd hi (fun h => h2 (SimpleGraph.Adj.symm h))
    · exact absurd h hne2
    · exact absurd h hne3
    · refine ⟨i + 1, ?_, ?_⟩
      · simpa [add_sub_cancel_right] using hi
      · simpa [fin5_add1_add1 i] using h
    · refine ⟨i - 1, ?_, ?_⟩
      · simpa [fin5_sub1_sub1 i] using h
      · simpa [sub_add_cancel] using hi
    · exact absurd h h1
    · exact absurd h h2
  choose cls hcls using hcls_ex
  -- For each i : Fin 5, every v with cls v = i - 1 or cls v = i + 1 is adjacent to c i
  have hcnt : ∀ i : Fin 5,
      (Finset.univ.filter (fun v : V => cls v = i - 1)).card +
      (Finset.univ.filter (fun v : V => cls v = i + 1)).card ≤ d := by
    intro i
    have hdisj : Disjoint
        (Finset.univ.filter (fun v : V => cls v = i - 1))
        (Finset.univ.filter (fun v : V => cls v = i + 1)) := by
      rw [Finset.disjoint_left]
      intro v h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact fin5_add1_ne_sub1 i (h2.symm.trans h1)
    rw [← Finset.card_union_of_disjoint hdisj]
    have hsub :
        Finset.univ.filter (fun v : V => cls v = i - 1) ∪
        Finset.univ.filter (fun v : V => cls v = i + 1) ⊆ G.neighborFinset (c i) := by
      intro v hv
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        SimpleGraph.mem_neighborFinset] at hv ⊢
      rcases hv with h1 | h2
      · have := (hcls v).2
        rw [h1, sub_add_cancel] at this
        exact SimpleGraph.Adj.symm this
      · have := (hcls v).1
        rw [h2, add_sub_cancel_right] at this
        exact SimpleGraph.Adj.symm this
    calc _ ≤ (G.neighborFinset (c i)).card := Finset.card_le_card hsub
      _ = G.degree (c i) := SimpleGraph.card_neighborFinset_eq_degree G (c i)
      _ ≤ d := hdeg (c i)
  -- Sum over i ∈ Fin 5: 2 * |V| ≤ 5 * d
  set a : Fin 5 → ℕ := fun i => (Finset.univ.filter (fun v : V => cls v = i)).card
  have hVsum : Fintype.card V = a 0 + a 1 + a 2 + a 3 + a 4 := by
    have h1 : Fintype.card V = ∑ i : Fin 5, a i := by
      rw [← Finset.card_univ]
      have := Finset.card_eq_sum_card_fiberwise (f := cls) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)
      exact this
    have huniv5 : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
    rw [h1, huniv5]
    simp [Finset.sum_insert, Finset.sum_singleton]
    ring
  have h2V : 2 * Fintype.card V ≤ 5 * d := by
    have h0 := hcnt 0
    have h1 := hcnt 1
    have h2 := hcnt 2
    have h3 := hcnt 3
    have h4 := hcnt 4
    change a 4 + a 1 ≤ d at h0
    change a 0 + a 2 ≤ d at h1
    change a 1 + a 3 ≤ d at h2
    change a 2 + a 4 ≤ d at h3
    change a 3 + a 0 ≤ d at h4
    omega
  have h2E : 2 * G.edgeFinset.card ≤ d * Fintype.card V := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges G]
    calc ∑ v : V, G.degree v
        ≤ ∑ _v : V, d := Finset.sum_le_sum fun v _ => hdeg v
      _ = Fintype.card V * d := by simp
      _ = d * Fintype.card V := mul_comm _ _
  calc 4 * G.edgeFinset.card
      = 2 * (2 * G.edgeFinset.card) := by ring
    _ ≤ 2 * (d * Fintype.card V) := Nat.mul_le_mul_left 2 h2E
    _ = d * (2 * Fintype.card V) := by ring
    _ ≤ d * (5 * d) := Nat.mul_le_mul_left d h2V
    _ = 5 * d ^ 2 := by ring

/-! ### Part 5: Dominating maximum clique (Theorem 3) & decomposition -/

private def IsFinsetClique {V : Type*} (G : SimpleGraph V) (K : Finset V) : Prop :=
  ∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v

private lemma exists_dominating_max_clique {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hfree : Is2K2Free G)
    (hno_iso : ∀ v : V, 0 < G.degree v)
    (htri : ∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z) :
    ∃ K : Finset V,
      IsFinsetClique G K ∧
      3 ≤ K.card ∧
      (∀ K' : Finset V, IsFinsetClique G K' → K'.card ≤ K.card) ∧
      (∀ v : V, v ∉ K → ∃ k ∈ K, G.Adj v k) := by
  classical
  let cliques := Finset.univ.filter (fun K : Finset V => IsFinsetClique G K)
  have htri_mem : ∃ K ∈ cliques, 3 ≤ K.card := by
    obtain ⟨x, y, z, hxy, hyz, hxz⟩ := htri
    have hne1 : x ≠ y := G.ne_of_adj hxy
    have hne2 : y ≠ z := G.ne_of_adj hyz
    have hne3 : x ≠ z := G.ne_of_adj hxz
    refine ⟨{x, y, z}, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro u hu v hv huv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
      rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
      · exact absurd rfl huv
      · exact hxy
      · exact hxz
      · exact SimpleGraph.Adj.symm hxy
      · exact absurd rfl huv
      · exact hyz
      · exact SimpleGraph.Adj.symm hxz
      · exact SimpleGraph.Adj.symm hyz
      · exact absurd rfl huv
    · rw [Finset.card_insert_of_notMem (by simp [hne1, hne3]),
          Finset.card_insert_of_notMem (by simp [hne2]), Finset.card_singleton]
  have hcl_ne : cliques.Nonempty := by
    obtain ⟨K, hK, _⟩ := htri_mem; exact ⟨K, hK⟩
  obtain ⟨K0, hK0, hmax0⟩ := Finset.exists_max_image cliques Finset.card hcl_ne
  set p := K0.card
  have hp3 : 3 ≤ p := by
    obtain ⟨Kt, hKt, hKt3⟩ := htri_mem
    exact le_trans hKt3 (hmax0 Kt hKt)
  let maxCliques := cliques.filter (fun K => K.card = p)
  have hmcl_ne : maxCliques.Nonempty := ⟨K0, Finset.mem_filter.mpr ⟨hK0, rfl⟩⟩
  let domSet : Finset V → Finset V :=
    fun K => Finset.univ.filter (fun u => u ∈ K ∨ ∃ k ∈ K, G.Adj u k)
  obtain ⟨K, hKmem, hdom_max⟩ := Finset.exists_max_image maxCliques (fun K => (domSet K).card) hmcl_ne
  have hKcl : IsFinsetClique G K := (Finset.mem_filter.mp (Finset.mem_filter.mp hKmem).1).2
  have hKcard : K.card = p := (Finset.mem_filter.mp hKmem).2
  have hKmax : ∀ K' : Finset V, IsFinsetClique G K' → K'.card ≤ K.card := by
    intro K' hK'
    rw [hKcard]
    exact hmax0 K' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK'⟩)
  refine ⟨K, hKcl, by omega, hKmax, ?_⟩
  intro v hvK
  by_contra hno
  push Not at hno
  -- v is not isolated, pick a neighbor w
  have hpos := hno_iso v
  rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos] at hpos
  obtain ⟨w, hw⟩ := hpos
  rw [SimpleGraph.mem_neighborFinset] at hw
  have hwK : w ∉ K := fun hwK => hno w hwK hw
  -- w misses at most one vertex of K
  have hmiss_le1 : ∀ k1 ∈ K, ∀ k2 ∈ K, ¬ G.Adj w k1 → ¬ G.Adj w k2 → k1 = k2 := by
    intro k1 hk1 k2 hk2 h1 h2
    by_contra hne
    rcases hfree v w k1 k2 hw (hKcl k1 hk1 k2 hk2 hne) with
      rfl | rfl | rfl | rfl | h | h | h | h
    · exact hvK hk1
    · exact hvK hk2
    · exact hwK hk1
    · exact hwK hk2
    · exact hno k1 hk1 h
    · exact hno k2 hk2 h
    · exact h1 h
    · exact h2 h
  -- w must miss at least one vertex k0 ∈ K (since K is a max clique)
  have hex_miss : ∃ k0 ∈ K, ¬ G.Adj w k0 := by
    by_contra hall
    push Not at hall
    have hcl' : IsFinsetClique G (insert w K) := by
      intro a ha b hb hab
      simp only [Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact absurd rfl hab
      · exact hall b hb
      · exact SimpleGraph.Adj.symm (hall a ha)
      · exact hKcl a ha b hb hab
    have := hKmax (insert w K) hcl'
    rw [Finset.card_insert_of_notMem hwK] at this
    omega
  obtain ⟨k0, hk0K, hwk0⟩ := hex_miss
  let K' := insert w (K.erase k0)
  have hK'cl : IsFinsetClique G K' := by
    intro a ha b hb hab
    simp only [K', Finset.mem_insert, Finset.mem_erase] at ha hb
    rcases ha with rfl | ⟨ha_ne, haK⟩ <;> rcases hb with rfl | ⟨hb_ne, hbK⟩
    · exact absurd rfl hab
    · by_contra hn
      exact hb_ne (hmiss_le1 b hbK k0 hk0K hn hwk0)
    · by_contra hn
      exact ha_ne (hmiss_le1 a haK k0 hk0K (fun h => hn (SimpleGraph.Adj.symm h)) hwk0)
    · exact hKcl a haK b hbK hab
  have hK'card : K'.card = p := by
    have hw_not : w ∉ K.erase k0 := fun h => hwK (Finset.mem_of_mem_erase h)
    rw [Finset.card_insert_of_notMem hw_not, Finset.card_erase_of_mem hk0K]
    omega
  have hK'mem : K' ∈ maxCliques :=
    Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK'cl⟩, hK'card⟩
  -- Every u ∈ domSet K is also in domSet K'
  have hsub : domSet K ⊆ domSet K' := by
    intro u hu
    simp only [domSet, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    rcases hu with huK | ⟨k, hkK, huk⟩
    · by_cases huk0 : u = k0
      · rw [huk0]
        -- k0 is adjacent to any k1 ∈ K \ {k0}
        have hcard_er : 2 ≤ (K.erase k0).card := by
          rw [Finset.card_erase_of_mem hk0K]; omega
        obtain ⟨k1, hk1⟩ := Finset.card_pos.mp (by omega : 0 < (K.erase k0).card)
        refine Or.inr ⟨k1, Finset.mem_insert_of_mem hk1, ?_⟩
        exact hKcl k0 hk0K k1 (Finset.mem_of_mem_erase hk1) (Finset.ne_of_mem_erase hk1).symm
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨huk0, huK⟩))
    · by_cases hk_eq : k = k0
      · rw [hk_eq] at huk
        by_cases hu_other : ∃ k1 ∈ K.erase k0, G.Adj u k1
        · obtain ⟨k1, hk1, huk1⟩ := hu_other
          exact Or.inr ⟨k1, Finset.mem_insert_of_mem hk1, huk1⟩
        · push Not at hu_other
          by_cases huw : G.Adj u w
          · exact Or.inr ⟨w, Finset.mem_insert_self w _, huw⟩
          · by_cases hu_eq_w : u = w
            · exact Or.inl (hu_eq_w ▸ Finset.mem_insert_self w _)
            · -- u adj k0, not adj to K \ {k0}, not adj w, u ≠ w => 2K2 with (v, w) or (k1, k2)
              have hu_ne_v : u ≠ v := fun huv => hno k0 hk0K (huv ▸ huk)
              have huv : ¬ G.Adj u v := by
                intro huv
                have hcard_er : 2 ≤ (K.erase k0).card := by
                  rw [Finset.card_erase_of_mem hk0K]; omega
                obtain ⟨k1, hk1, k2, hk2, hk12⟩ := Finset.one_lt_card.mp (by omega : 1 < (K.erase k0).card)
                rcases hfree u v k1 k2 huv (hKcl k1 (Finset.mem_of_mem_erase hk1) k2
                    (Finset.mem_of_mem_erase hk2) hk12) with
                  rfl | rfl | rfl | rfl | h | h | h | h
                · exact hu_other k2 hk2 (hKcl u (Finset.mem_of_mem_erase hk1) k2 (Finset.mem_of_mem_erase hk2) hk12)
                · exact hu_other k1 hk1 (hKcl u (Finset.mem_of_mem_erase hk2) k1 (Finset.mem_of_mem_erase hk1) hk12.symm)
                · exact hvK (Finset.mem_of_mem_erase hk1)
                · exact hvK (Finset.mem_of_mem_erase hk2)
                · exact hu_other k1 hk1 h
                · exact hu_other k2 hk2 h
                · exact hno k1 (Finset.mem_of_mem_erase hk1) h
                · exact hno k2 (Finset.mem_of_mem_erase hk2) h
              exfalso
              rcases hfree u k0 v w huk hw with rfl | rfl | rfl | rfl | h | h | h | h
              · exact hu_ne_v rfl
              · exact hu_eq_w rfl
              · exact hvK hk0K
              · exact hwK hk0K
              · exact huv h
              · exact huw h
              · exact hno k0 hk0K (SimpleGraph.Adj.symm h)
              · exact hwk0 (SimpleGraph.Adj.symm h)
      · exact Or.inr ⟨k, Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hk_eq, hkK⟩), huk⟩
  have hv_not : v ∉ domSet K := by
    simp only [domSet, Finset.mem_filter, Finset.mem_univ, true_and, not_or, not_exists]
    exact ⟨hvK, fun k ⟨hk, hvk⟩ => hno k hk hvk⟩
  have hv_in : v ∈ domSet K' := by
    simp only [domSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr ⟨w, Finset.mem_insert_self w _, hw⟩
  have hlt : (domSet K).card < (domSet K').card := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩)
    intro heq
    exact hv_not (heq ▸ hv_in)
  exact absurd (hdom_max K' hK'mem) (not_le_of_gt hlt)

/-! ### Part 6: Clique decomposition identities -/

private lemma clique_decomp_identities {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hdeg : ∀ v, G.degree v ≤ d)
    (K : Finset V) (hKcl : IsFinsetClique G K) :
    let Y := Finset.univ \ K
    let c : V → ℕ := fun y => (G.neighborFinset y ∩ K).card
    let eKY := ∑ y ∈ Y, c y
    let eY2 := ∑ y ∈ Y, (G.neighborFinset y ∩ Y).card
    2 * G.edgeFinset.card = K.card * (K.card - 1) + 2 * eKY + eY2 ∧
    eKY ≤ K.card * (d + 1 - K.card) ∧
    (∀ y ∈ Y, c y + (G.neighborFinset y ∩ Y).card = G.degree y) := by
  intro Y c eKY eY2
  have hdisj : Disjoint K Y := Finset.disjoint_sdiff
  have hunion : K ∪ Y = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ K)
  have hdeg_split : ∀ v : V,
      (G.neighborFinset v ∩ K).card + (G.neighborFinset v ∩ Y).card = G.degree v := by
    intro v
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisj))]
    rw [← Finset.inter_union_distrib_left, hunion, Finset.inter_univ,
      SimpleGraph.card_neighborFinset_eq_degree]
  have hK_deg : ∀ k ∈ K, (G.neighborFinset k ∩ K).card = K.card - 1 := by
    intro k hk
    have heq : G.neighborFinset k ∩ K = K.erase k := by
      ext x
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
      constructor
      · intro ⟨hadj, hxK⟩; exact ⟨(G.ne_of_adj hadj).symm, hxK⟩
      · intro ⟨hne, hxK⟩; exact ⟨hKcl k hk x hxK hne.symm, hxK⟩
    rw [heq, Finset.card_erase_of_mem hk]
  have heKY_eq : ∑ k ∈ K, (G.neighborFinset k ∩ Y).card = eKY := by
    have hL : ∀ k ∈ K, (G.neighborFinset k ∩ Y).card = ∑ y ∈ Y, (if G.Adj k y then 1 else 0) := by
      intro k _
      rw [← Finset.card_filter]
      congr 1; ext y
      simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_comm]
    have hR : ∀ y ∈ Y, c y = ∑ k ∈ K, (if G.Adj k y then 1 else 0) := by
      intro y _
      dsimp only [c]
      rw [← Finset.card_filter]
      congr 1; ext k
      simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
    calc ∑ k ∈ K, (G.neighborFinset k ∩ Y).card
        = ∑ k ∈ K, ∑ y ∈ Y, (if G.Adj k y then 1 else 0) := Finset.sum_congr rfl hL
      _ = ∑ y ∈ Y, ∑ k ∈ K, (if G.Adj k y then 1 else 0) := Finset.sum_comm
      _ = ∑ y ∈ Y, c y := (Finset.sum_congr rfl hR).symm
  refine ⟨?_, ?_, fun y _ => hdeg_split y⟩
  · rw [← SimpleGraph.sum_degrees_eq_twice_card_edges G]
    have hsum_all : ∑ v : V, G.degree v = ∑ k ∈ K, G.degree k + ∑ y ∈ Y, G.degree y := by
      rw [← Finset.sum_union hdisj, hunion]
    have hsum_K : ∑ k ∈ K, G.degree k = K.card * (K.card - 1) + eKY := by
      have : ∑ k ∈ K, G.degree k =
          ∑ k ∈ K, ((G.neighborFinset k ∩ K).card + (G.neighborFinset k ∩ Y).card) :=
        Finset.sum_congr rfl fun k _ => (hdeg_split k).symm
      rw [this, Finset.sum_add_distrib, Finset.sum_congr rfl hK_deg, heKY_eq]
      simp
    have hsum_Y : ∑ y ∈ Y, G.degree y = eKY + eY2 := by
      have : ∑ y ∈ Y, G.degree y =
          ∑ y ∈ Y, (c y + (G.neighborFinset y ∩ Y).card) :=
        Finset.sum_congr rfl fun y _ => (hdeg_split y).symm
      rw [this, Finset.sum_add_distrib]
    omega
  · rw [← heKY_eq]
    calc ∑ k ∈ K, (G.neighborFinset k ∩ Y).card
        ≤ ∑ _k ∈ K, (d + 1 - K.card) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have h1 := hdeg_split k
          have h2 := hK_deg k hk
          have h3 := hdeg k
          omega
      _ = K.card * (d + 1 - K.card) := by simp

/-! ### Part 7: Case 3a — p ≥ 5 -/

private lemma case_p_ge_5 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hfree : Is2K2Free G) (hdeg : ∀ v, G.degree v ≤ d)
    (K : Finset V) (hKcl : IsFinsetClique G K) (hp5 : 5 ≤ K.card)
    (hdom : ∀ v : V, v ∉ K → ∃ k ∈ K, G.Adj v k) :
    4 * G.edgeFinset.card ≤ 5 * d ^ 2 := by
  set p := K.card
  set Y := Finset.univ \ K
  let c : V → ℕ := fun y => (G.neighborFinset y ∩ K).card
  set eKY := ∑ y ∈ Y, c y
  set eY2 := ∑ y ∈ Y, (G.neighborFinset y ∩ Y).card
  obtain ⟨h2E, heKY_le, hdegY⟩ := clique_decomp_identities G hdeg K hKcl
  have hp_le_d : p - 1 ≤ d := by
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
    have hsub : K.erase k ⊆ G.neighborFinset k := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset]
      exact hKcl k hk x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx).symm
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hk, SimpleGraph.card_neighborFinset_eq_degree] at hcard
    exact le_trans hcard (hdeg k)
  -- For every edge (u, v) in Y, c u + c v ≥ p - 1
  have hedge_c : ∀ u ∈ Y, ∀ v ∈ Y, G.Adj u v → p - 1 ≤ c u + c v := by
    intro u hu v hv huv
    have hmiss : (K \ (G.neighborFinset u ∪ G.neighborFinset v)).card ≤ 1 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨k1, hk1, k2, hk2, hk12⟩ := Finset.one_lt_card.mp hgt
      simp only [Finset.mem_sdiff, Finset.mem_union, SimpleGraph.mem_neighborFinset, not_or] at hk1 hk2
      have huK : u ∉ K := (Finset.mem_sdiff.mp hu).2
      have hvK : v ∉ K := (Finset.mem_sdiff.mp hv).2
      rcases hfree u v k1 k2 huv (hKcl k1 hk1.1 k2 hk2.1 hk12) with
        rfl | rfl | rfl | rfl | h | h | h | h
      · exact huK hk1.1
      · exact huK hk2.1
      · exact hvK hk1.1
      · exact hvK hk2.1
      · exact hk1.2.1 h
      · exact hk2.2.1 h
      · exact hk1.2.2 h
      · exact hk2.2.2 h
    have hcov : p ≤ c u + c v +
        (K \ (G.neighborFinset u ∪ G.neighborFinset v)).card := by
      have hsub : K ⊆ (G.neighborFinset u ∩ K) ∪ (G.neighborFinset v ∩ K) ∪
          (K \ (G.neighborFinset u ∪ G.neighborFinset v)) := by
        intro k hk
        simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
        by_cases h1 : k ∈ G.neighborFinset u
        · exact Or.inl (Or.inl ⟨h1, hk⟩)
        · by_cases h2 : k ∈ G.neighborFinset v
          · exact Or.inl (Or.inr ⟨h2, hk⟩)
          · exact Or.inr ⟨hk, fun h => h.elim h1 h2⟩
      calc p = K.card := rfl
        _ ≤ ((G.neighborFinset u ∩ K) ∪ (G.neighborFinset v ∩ K) ∪
              (K \ (G.neighborFinset u ∪ G.neighborFinset v))).card := Finset.card_le_card hsub
        _ ≤ ((G.neighborFinset u ∩ K) ∪ (G.neighborFinset v ∩ K)).card +
              (K \ (G.neighborFinset u ∪ G.neighborFinset v)).card := Finset.card_union_le _ _
        _ ≤ (G.neighborFinset u ∩ K).card + (G.neighborFinset v ∩ K).card +
              (K \ (G.neighborFinset u ∪ G.neighborFinset v)).card := by
            gcongr; exact Finset.card_union_le _ _
    omega
  -- Sum (c u + c v) over directed edges (u, v) in Y: (p - 1) * eY2 ≤ 2 * ∑ y ∈ Y, c y * d_Y(y)
  have heY2_bound : (p - 1) * eY2 ≤ 2 * (d - 1) * eKY := by
    have h1 : (p - 1) * eY2 ≤ ∑ u ∈ Y, ∑ v ∈ G.neighborFinset u ∩ Y, (c u + c v) := by
      calc (p - 1) * eY2
          = ∑ u ∈ Y, ∑ _v ∈ G.neighborFinset u ∩ Y, (p - 1) := by
            simp [eY2, Finset.mul_sum, Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ u ∈ Y, ∑ v ∈ G.neighborFinset u ∩ Y, (c u + c v) := by
            refine Finset.sum_le_sum fun u hu => Finset.sum_le_sum fun v hv => ?_
            simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hv
            exact hedge_c u hu v hv.2 hv.1
    have h2 : ∑ u ∈ Y, ∑ v ∈ G.neighborFinset u ∩ Y, (c u + c v) =
        2 * ∑ u ∈ Y, c u * (G.neighborFinset u ∩ Y).card := by
      simp_rw [Finset.sum_add_distrib]
      have hleft : ∑ u ∈ Y, ∑ _v ∈ G.neighborFinset u ∩ Y, c u =
          ∑ u ∈ Y, c u * (G.neighborFinset u ∩ Y).card := by
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
      have hright : ∑ u ∈ Y, ∑ v ∈ G.neighborFinset u ∩ Y, c v =
          ∑ v ∈ Y, c v * (G.neighborFinset v ∩ Y).card := by
        have hstep : ∀ u ∈ Y, ∑ v ∈ G.neighborFinset u ∩ Y, c v =
            ∑ v ∈ Y, if G.Adj u v then c v else 0 := by
          intro u _
          rw [← Finset.sum_filter]
          congr 1; ext v
          simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_comm]
        rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        have : ∑ u ∈ Y, (if G.Adj u v then c v else 0) =
            ∑ _u ∈ G.neighborFinset v ∩ Y, c v := by
          rw [← Finset.sum_filter]
          congr 1; ext u
          simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
        rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hleft, hright]; ring
    have h3 : ∑ u ∈ Y, c u * (G.neighborFinset u ∩ Y).card ≤ (d - 1) * eKY := by
      calc ∑ u ∈ Y, c u * (G.neighborFinset u ∩ Y).card
          ≤ ∑ u ∈ Y, c u * (d - 1) := by
            refine Finset.sum_le_sum fun u hu => Nat.mul_le_mul_left (c u) ?_
            have hcu : 1 ≤ c u := by
              obtain ⟨k, hkK, huk⟩ := hdom u (Finset.mem_sdiff.mp hu).2
              exact Finset.card_pos.mpr ⟨k, Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset G u k).mpr huk, hkK⟩⟩
            have hdY : c u + (G.neighborFinset u ∩ Y).card = G.degree u := hdegY u hu
            have hdu := hdeg u
            omega
        _ = (d - 1) * eKY := by rw [← Finset.sum_mul, mul_comm]
    linarith
  -- Now algebraic finish in ℤ: 4*(p-1)*|E| ≤ 5*(p-1)*d^2
  have h4E : 2 * (p - 1) * (2 * G.edgeFinset.card) ≤ 5 * (p - 1) * d ^ 2 := by
    have hcomb : 2 * (p - 1) * (2 * G.edgeFinset.card) ≤
        2 * (p - 1) * (p * (p - 1)) + 4 * (p - 1) * eKY + 4 * (d - 1) * eKY := by
      have hmul := Nat.mul_le_mul_left 2 heY2_bound
      have hmulE : 2 * (p - 1) * (2 * G.edgeFinset.card) =
          2 * (p - 1) * (p * (p - 1)) + 4 * (p - 1) * eKY + 2 * ((p - 1) * eY2) := by
        rw [h2E]; ring
      linarith
    have hcoef : 4 * (p - 1) * eKY + 4 * (d - 1) * eKY ≤
        (4 * (p - 1) + 4 * (d - 1)) * (p * (d + 1 - p)) := by
      have : 4 * (p - 1) * eKY + 4 * (d - 1) * eKY = (4 * (p - 1) + 4 * (d - 1)) * eKY := by ring
      rw [this]
      exact Nat.mul_le_mul_left _ heKY_le
    have hchain : 2 * (p - 1) * (2 * G.edgeFinset.card) ≤
        2 * (p - 1) * (p * (p - 1)) + (4 * (p - 1) + 4 * (d - 1)) * (p * (d + 1 - p)) := by
      linarith
    zify [show 1 ≤ p by omega, show 1 ≤ d by omega, show p ≤ d + 1 by omega] at hchain ⊢
    have hdiff : (5 * ((p : ℤ) - 1) * (d : ℤ) ^ 2) -
        (2 * ((p : ℤ) - 1) * ((p : ℤ) * ((p : ℤ) - 1)) +
         (4 * ((p : ℤ) - 1) + 4 * ((d : ℤ) - 1)) * ((p : ℤ) * ((d : ℤ) + 1 - (p : ℤ)))) =
        ((p : ℤ) - 5) * (d : ℤ) ^ 2 + 4 * (p : ℤ) * (d : ℤ) +
        2 * (p : ℤ) * ((p : ℤ) - 1) * ((p : ℤ) - 3) := by ring
    have hp5z : (5 : ℤ) ≤ p := by exact_mod_cast hp5
    have hdz : (0 : ℤ) ≤ d := by positivity
    have hnonneg : 0 ≤ ((p : ℤ) - 5) * (d : ℤ) ^ 2 + 4 * (p : ℤ) * (d : ℤ) +
        2 * (p : ℤ) * ((p : ℤ) - 1) * ((p : ℤ) - 3) := by
      have t1 : 0 ≤ ((p : ℤ) - 5) * (d : ℤ) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
      have t2 : 0 ≤ 4 * (p : ℤ) * (d : ℤ) := by positivity
      have t3 : 0 ≤ 2 * (p : ℤ) * ((p : ℤ) - 1) * ((p : ℤ) - 3) := by
        have : 0 ≤ (p : ℤ) - 1 := by linarith
        have : 0 ≤ (p : ℤ) - 3 := by linarith
        positivity
      linarith
    linarith
  have hp1_pos : 0 < p - 1 := by omega
  have hmul_eq : (p - 1) * (4 * G.edgeFinset.card) ≤ (p - 1) * (5 * d ^ 2) := by
    linarith
  exact Nat.le_of_mul_le_mul_left hmul_eq hp1_pos

/-! ### Part 8: Case 3b — p = 4 -/

private lemma p4_arith {d e E1B A1 s eKY eY2 bsum : ℕ}
    (hd3 : 3 ≤ d)
    (heKY_split : eKY = A1 + s)
    (heKY_le4 : A1 + s ≤ 4 * (d - 3))
    (heY2_split : eY2 = E1B + bsum)
    (hB_degY : 2 * bsum ≤ (d - 2) * s)
    (hE1B_le_prod : E1B ≤ (d - 1) * (d - 2))
    (hE1B_le_A1 : E1B ≤ A1 * (d - 1))
    (h4E_eq : 4 * e = 24 + 4 * eKY + 2 * eY2) :
    4 * e ≤ 5 * d ^ 2 := by
  by_cases hA1_le : A1 ≤ d - 2
  · have hbound : 4 * e ≤
        24 + 4 * (4 * (d - 3)) + 2 * (A1 * (d - 1)) + (d - 2) * s := by omega
    have hstep : (d - 2) * s ≤ (d - 2) * (4 * (d - 3) - A1) :=
      Nat.mul_le_mul_left (d - 2) (by omega)
    have hcomb : 4 * e ≤
        24 + 4 * (4 * (d - 3)) + 2 * (A1 * (d - 1)) + (d - 2) * (4 * (d - 3) - A1) := by omega
    zify [show 1 ≤ d by omega, show 2 ≤ d by omega, show 3 ≤ d by omega,
          show A1 ≤ 4 * (d - 3) by omega] at hcomb hA1_le ⊢
    have hmul : (d : ℤ) * (A1 : ℤ) ≤ (d : ℤ) * ((d : ℤ) - 2) :=
      mul_le_mul_of_nonneg_left hA1_le (by positivity)
    linarith
  · push Not at hA1_le
    have hs_le : s ≤ 3 * d - 10 := by omega
    have h1 : (d - 2) * s ≤ (d - 2) * (3 * d - 10) := Nat.mul_le_mul_left _ hs_le
    have hbound : 4 * e ≤
        24 + 4 * (4 * (d - 3)) + 2 * ((d - 1) * (d - 2)) + (d - 2) * (3 * d - 10) := by omega
    zify [show 1 ≤ d by omega, show 2 ≤ d by omega, show 3 ≤ d by omega,
          show 10 ≤ 3 * d by omega] at hbound ⊢
    linarith

private lemma case_p_eq_4 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hfree : Is2K2Free G) (hdeg : ∀ v, G.degree v ≤ d)
    (K : Finset V) (hKcl : IsFinsetClique G K) (hp4 : K.card = 4)
    (hKmax : ∀ K' : Finset V, IsFinsetClique G K' → K'.card ≤ K.card)
    (hdom : ∀ v : V, v ∉ K → ∃ k ∈ K, G.Adj v k) :
    4 * G.edgeFinset.card ≤ 5 * d ^ 2 := by
  set Y := Finset.univ \ K
  let c : V → ℕ := fun y => (G.neighborFinset y ∩ K).card
  set eKY := ∑ y ∈ Y, c y
  set eY2 := ∑ y ∈ Y, (G.neighborFinset y ∩ Y).card
  obtain ⟨h2E, heKY_le, hdegY⟩ := clique_decomp_identities G hdeg K hKcl
  have hd3 : 3 ≤ d := by
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
    have hsub : K.erase k ⊆ G.neighborFinset k := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset]
      exact hKcl k hk x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx).symm
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hk, SimpleGraph.card_neighborFinset_eq_degree] at hcard
    have := hdeg k
    omega
  have hc_range : ∀ y ∈ Y, 1 ≤ c y ∧ c y ≤ 3 := by
    intro y hy
    have hyK : y ∉ K := (Finset.mem_sdiff.mp hy).2
    refine ⟨?_, ?_⟩
    · obtain ⟨k, hkK, hyk⟩ := hdom y hyK
      exact Finset.card_pos.mpr ⟨k, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G y k).mpr hyk, hkK⟩⟩
    · by_contra hgt
      push Not at hgt
      have hle : c y ≤ 4 := le_trans (Finset.card_le_card Finset.inter_subset_right) (by omega)
      have hceq : c y = 4 := by omega
      have hsub : G.neighborFinset y ∩ K = K :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by dsimp only [c] at hceq; omega)
      have hcl' : IsFinsetClique G (insert y K) := by
        intro a ha b hb hab
        simp only [Finset.mem_insert] at ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact absurd (ha.trans hb.symm) hab
        · rw [ha]; have : b ∈ G.neighborFinset y ∩ K := hsub.symm ▸ hb
          exact (SimpleGraph.mem_neighborFinset G y b).mp (Finset.mem_inter.mp this).1
        · rw [hb]; have : a ∈ G.neighborFinset y ∩ K := hsub.symm ▸ ha
          exact SimpleGraph.Adj.symm ((SimpleGraph.mem_neighborFinset G y a).mp (Finset.mem_inter.mp this).1)
        · exact hKcl a ha b hb hab
      have := hKmax (insert y K) hcl'
      rw [Finset.card_insert_of_notMem hyK] at this
      omega
  set A1 := Y.filter (fun y => c y = 1)
  set B := Y.filter (fun y => 2 ≤ c y)
  have hdisjAB : Disjoint A1 B := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [A1, B, Finset.mem_filter] at h1 h2
    omega
  have hunionAB : A1 ∪ B = Y := by
    ext y
    simp only [Finset.mem_union, A1, B, Finset.mem_filter]
    constructor
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩); exact hy; exact hy
    · intro hy; have h1 := (hc_range y hy).1; by_cases h : c y = 1; exact Or.inl ⟨hy, h⟩; exact Or.inr ⟨hy, by omega⟩
  -- A1 is an independent set
  have hA1_ind : ∀ u ∈ A1, ∀ v ∈ A1, ¬ G.Adj u v := by
    intro u hu v hv huv
    simp only [A1, Finset.mem_filter] at hu hv
    have hmiss : 2 ≤ (K \ (G.neighborFinset u ∪ G.neighborFinset v)).card := by
      have hcov : K.card ≤ (G.neighborFinset u ∩ K).card + (G.neighborFinset v ∩ K).card +
          (K \ (G.neighborFinset u ∪ G.neighborFinset v)).card := by
        have hsub : K ⊆ (G.neighborFinset u ∩ K) ∪ (G.neighborFinset v ∩ K) ∪
            (K \ (G.neighborFinset u ∪ G.neighborFinset v)) := by
          intro k hk
          simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
          by_cases h1 : k ∈ G.neighborFinset u
          · exact Or.inl (Or.inl ⟨h1, hk⟩)
          · by_cases h2 : k ∈ G.neighborFinset v
            · exact Or.inl (Or.inr ⟨h2, hk⟩)
            · exact Or.inr ⟨hk, fun h => h.elim h1 h2⟩
        calc K.card ≤ _ := Finset.card_le_card hsub
          _ ≤ ((G.neighborFinset u ∩ K) ∪ (G.neighborFinset v ∩ K)).card +
                (K \ (G.neighborFinset u ∪ G.neighborFinset v)).card := Finset.card_union_le _ _
          _ ≤ _ := by gcongr; exact Finset.card_union_le _ _
      change K.card ≤ c u + c v + (K \ (G.neighborFinset u ∪ G.neighborFinset v)).card at hcov
      omega
    obtain ⟨k1, hk1, k2, hk2, hk12⟩ := Finset.one_lt_card.mp (by omega : 1 < (K \ (G.neighborFinset u ∪ G.neighborFinset v)).card)
    simp only [Finset.mem_sdiff, Finset.mem_union, SimpleGraph.mem_neighborFinset, not_or] at hk1 hk2
    have huK : u ∉ K := (Finset.mem_sdiff.mp hu.1).2
    have hvK : v ∉ K := (Finset.mem_sdiff.mp hv.1).2
    rcases hfree u v k1 k2 huv (hKcl k1 hk1.1 k2 hk2.1 hk12) with
      rfl | rfl | rfl | rfl | h | h | h | h
    · exact huK hk1.1
    · exact huK hk2.1
    · exact hvK hk1.1
    · exact hvK hk2.1
    · exact hk1.2.1 h
    · exact hk2.2.1 h
    · exact hk1.2.2 h
    · exact hk2.2.2 h
  -- Bound E(A1, B) := ∑ x ∈ A1, (G.neighborFinset x ∩ B).card ≤ (d - 1) * (d - 2)
  set E1B := ∑ x ∈ A1, (G.neighborFinset x ∩ B).card
  have hE1B_le_prod : E1B ≤ (d - 1) * (d - 2) := by
    by_cases hBne : B.Nonempty
    · obtain ⟨b, hbB, hmax⟩ := Finset.exists_max_image B (fun y => (G.neighborFinset y ∩ A1).card) hBne
      set N1 := G.neighborFinset b ∩ A1
      set N2 := G.neighborFinset b ∩ B
      have hcov : ∀ x ∈ A1, ∀ y ∈ B, G.Adj x y → x ∈ N1 ∨ y ∈ N2 := by
        intro x hxA1 y hyB hxy
        by_contra hboth
        push Not at hboth
        obtain ⟨hxN1, hyN2⟩ := hboth
        have hy_ne_b : y ≠ b := by
          intro hyb
          exact hxN1 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G b x).mpr (SimpleGraph.Adj.symm (hyb ▸ hxy)), hxA1⟩)
        have hsub : N1 ⊆ G.neighborFinset y ∩ A1 := by
          intro a ha
          simp only [N1, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at ha ⊢
          refine ⟨?_, ha.2⟩
          rcases hfree a b x y (SimpleGraph.Adj.symm ha.1) hxy with h | h | h | h | h | h | h | h
          · exact absurd (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G b x).mpr (h ▸ ha.1), hxA1⟩) hxN1
          · exact absurd (h ▸ ha.2) (Finset.disjoint_right.mp hdisjAB hyB)
          · exact absurd (h ▸ hxA1) (Finset.disjoint_right.mp hdisjAB hbB)
          · exact absurd h.symm hy_ne_b
          · exact absurd h (hA1_ind a ha.2 x hxA1)
          · exact SimpleGraph.Adj.symm h
          · exact absurd (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G b x).mpr h, hxA1⟩) hxN1
          · exact absurd (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G b y).mpr h, hyB⟩) hyN2
        have hlt : N1.card < (G.neighborFinset y ∩ A1).card := by
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩)
          intro heq
          have : x ∈ N1 := heq ▸ Finset.mem_inter.mpr
            ⟨(SimpleGraph.mem_neighborFinset G y x).mpr (SimpleGraph.Adj.symm hxy), hxA1⟩
          exact hxN1 this
        exact absurd (hmax y hyB) (not_le_of_gt hlt)
      -- Count E1B ≤ ∑ x ∈ N1, |N(x) ∩ B| + ∑ y ∈ N2, |N(y) ∩ A1|
      have hsplit : E1B ≤ ∑ x ∈ N1, (G.neighborFinset x ∩ B).card +
          ∑ y ∈ N2, (G.neighborFinset y ∩ A1).card := by
        have hL1 : ∀ x ∈ A1, (G.neighborFinset x ∩ B).card =
            ∑ y ∈ B, (if G.Adj x y then 1 else 0) := by
          intro x _; rw [← Finset.card_filter]
          congr 1; ext y; simp [Finset.mem_inter, SimpleGraph.mem_neighborFinset, and_comm]
        have hS1 : ∑ x ∈ N1, (G.neighborFinset x ∩ B).card =
            ∑ x ∈ A1, ∑ y ∈ B, (if x ∈ N1 ∧ G.Adj x y then 1 else 0) := by
          rw [← Finset.sum_subset (Finset.inter_subset_right : N1 ⊆ A1)]
          · refine Finset.sum_congr rfl fun x hx => ?_
            rw [hL1 x (Finset.inter_subset_right hx)]
            have hx' : x ∈ N1 := hx
            refine Finset.sum_congr rfl fun y _ => by simp [hx']
          · intro x _ hxN1
            have hxN1' : x ∉ N1 := hxN1
            simp [hxN1']
        have hS2 : ∑ y ∈ N2, (G.neighborFinset y ∩ A1).card =
            ∑ x ∈ A1, ∑ y ∈ B, (if y ∈ N2 ∧ G.Adj x y then 1 else 0) := by
          rw [Finset.sum_comm]
          rw [← Finset.sum_subset (Finset.inter_subset_right : N2 ⊆ B)]
          · refine Finset.sum_congr rfl fun y hy => ?_
            rw [← Finset.card_filter]
            congr 1; ext x
            simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter]
            exact ⟨fun ⟨h1, h2⟩ => ⟨h2, hy, h1.symm⟩, fun ⟨h1, _, h2⟩ => ⟨h2.symm, h1⟩⟩
          · intro y _ hyN2
            have hyN2' : y ∉ N2 := hyN2
            simp [hyN2']
        dsimp only [E1B]
        rw [Finset.sum_congr rfl hL1, hS1, hS2, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun x hx => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun y hy => ?_
        by_cases hxy : G.Adj x y
        · rcases hcov x hx y hy hxy with h1 | h2
          · simp [h1, hxy]
          · simp [h2, hxy]
        · simp [hxy]
      have hN1_bound : ∑ x ∈ N1, (G.neighborFinset x ∩ B).card ≤ N1.card * (d - 1) := by
        calc _ ≤ ∑ _x ∈ N1, (d - 1) := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hxA1 : x ∈ A1 := Finset.inter_subset_right hx
              have hxY : x ∈ Y := (Finset.mem_filter.mp hxA1).1
              have hcx : c x = 1 := (Finset.mem_filter.mp hxA1).2
              have h1 : (G.neighborFinset x ∩ B).card ≤ (G.neighborFinset x ∩ Y).card :=
                Finset.card_le_card (Finset.inter_subset_inter_left (by rw [← hunionAB]; exact Finset.subset_union_right))
              have h2 : c x + (G.neighborFinset x ∩ Y).card = G.degree x := hdegY x hxY
              have h3 := hdeg x
              omega
          _ = N1.card * (d - 1) := by simp
      have hN2_bound : ∑ y ∈ N2, (G.neighborFinset y ∩ A1).card ≤ N2.card * (d - 2) := by
        calc _ ≤ ∑ _y ∈ N2, (d - 2) := by
              refine Finset.sum_le_sum fun y hy => ?_
              have hyB : y ∈ B := Finset.inter_subset_right hy
              have hyY : y ∈ Y := (Finset.mem_filter.mp hyB).1
              have hcy : 2 ≤ c y := (Finset.mem_filter.mp hyB).2
              have h1 : (G.neighborFinset y ∩ A1).card ≤ (G.neighborFinset y ∩ Y).card :=
                Finset.card_le_card (Finset.inter_subset_inter_left (by rw [← hunionAB]; exact Finset.subset_union_left))
              have h2 : c y + (G.neighborFinset y ∩ Y).card = G.degree y := hdegY y hyY
              have h3 := hdeg y
              omega
          _ = N2.card * (d - 2) := by simp
      have hN12_sum : N1.card + N2.card ≤ d - 2 := by
        have hdisjN : Disjoint N1 N2 :=
          Finset.disjoint_of_subset_left Finset.inter_subset_right
            (Finset.disjoint_of_subset_right Finset.inter_subset_right hdisjAB)
        rw [← Finset.card_union_of_disjoint hdisjN, ← Finset.inter_union_distrib_left, hunionAB]
        have hbY : b ∈ Y := (Finset.mem_filter.mp hbB).1
        have hcb : 2 ≤ c b := (Finset.mem_filter.mp hbB).2
        have h1 : c b + (G.neighborFinset b ∩ Y).card = G.degree b := hdegY b hbY
        have h2 := hdeg b
        omega
      calc E1B ≤ N1.card * (d - 1) + N2.card * (d - 2) := by omega
        _ ≤ N1.card * (d - 1) + N2.card * (d - 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _
        _ = (N1.card + N2.card) * (d - 1) := by ring
        _ ≤ (d - 2) * (d - 1) := Nat.mul_le_mul_right _ hN12_sum
        _ = (d - 1) * (d - 2) := mul_comm _ _
    · rw [Finset.not_nonempty_iff_eq_empty] at hBne
      have : E1B = 0 := by simp [E1B, hBne]
      omega
  have hE1B_le_A1 : E1B ≤ A1.card * (d - 1) := by
    calc E1B ≤ ∑ _x ∈ A1, (d - 1) := by
          refine Finset.sum_le_sum fun x hx => ?_
          have hxY : x ∈ Y := (Finset.mem_filter.mp hx).1
          have hcx : c x = 1 := (Finset.mem_filter.mp hx).2
          have h1 : (G.neighborFinset x ∩ B).card ≤ (G.neighborFinset x ∩ Y).card :=
            Finset.card_le_card (Finset.inter_subset_inter_left (by rw [← hunionAB]; exact Finset.subset_union_right))
          have h2 : c x + (G.neighborFinset x ∩ Y).card = G.degree x := hdegY x hxY
          have h3 := hdeg x
          omega
      _ = A1.card * (d - 1) := by simp
  -- Split eY2 and eKY over A1 and B
  set s := ∑ y ∈ B, c y
  have heKY_split : eKY = A1.card + s := by
    have : eKY = ∑ y ∈ A1, c y + ∑ y ∈ B, c y := by
      rw [← Finset.sum_union hdisjAB, hunionAB]
    rw [this]
    have hA1c : ∑ y ∈ A1, c y = A1.card := by
      calc ∑ y ∈ A1, c y = ∑ _y ∈ A1, 1 := Finset.sum_congr rfl fun y hy => (Finset.mem_filter.mp hy).2
        _ = A1.card := by simp
    rw [hA1c]
  have h2B_le_s : 2 * B.card ≤ s := by
    calc 2 * B.card = ∑ _y ∈ B, 2 := by simp [mul_comm]
      _ ≤ ∑ y ∈ B, c y := Finset.sum_le_sum fun y hy => (Finset.mem_filter.mp hy).2
  have heY2_split : eY2 = E1B + ∑ y ∈ B, (G.neighborFinset y ∩ Y).card := by
    have : eY2 = ∑ y ∈ A1, (G.neighborFinset y ∩ Y).card + ∑ y ∈ B, (G.neighborFinset y ∩ Y).card := by
      rw [← Finset.sum_union hdisjAB, hunionAB]
    rw [this]
    congr 1
    refine Finset.sum_congr rfl fun x hx => ?_
    congr 1; ext y
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    rw [← hunionAB, Finset.mem_union]
    exact ⟨fun ⟨hxy, h⟩ => ⟨hxy, h.resolve_left (fun hyA1 => hA1_ind x hx y hyA1 hxy)⟩,
           fun ⟨hxy, hyB⟩ => ⟨hxy, Or.inr hyB⟩⟩
  have hB_degY : 2 * (∑ y ∈ B, (G.neighborFinset y ∩ Y).card) ≤ (d - 2) * s := by
    have h1 : ∑ y ∈ B, (G.neighborFinset y ∩ Y).card ≤ B.card * (d - 2) := by
      calc _ ≤ ∑ _y ∈ B, (d - 2) := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hyY : y ∈ Y := (Finset.mem_filter.mp hy).1
            have hcy : 2 ≤ c y := (Finset.mem_filter.mp hy).2
            have hdY : c y + (G.neighborFinset y ∩ Y).card = G.degree y := hdegY y hyY
            have hdy := hdeg y
            omega
        _ = B.card * (d - 2) := by simp
    calc 2 * (∑ y ∈ B, (G.neighborFinset y ∩ Y).card)
        ≤ 2 * (B.card * (d - 2)) := Nat.mul_le_mul_left 2 h1
      _ = (d - 2) * (2 * B.card) := by ring
      _ ≤ (d - 2) * s := Nat.mul_le_mul_left (d - 2) h2B_le_s
  -- Final algebraic check: 4*|E| = 24 + 4*eKY + 2*eY2 ≤ 5*d^2
  have heKY_le4 : A1.card + s ≤ 4 * (d - 3) := by
    rw [← heKY_split]
    have : d + 1 - 4 = d - 3 := by omega
    simpa [hp4, this] using heKY_le
  have h4E_eq : 4 * G.edgeFinset.card = 24 + 4 * eKY + 2 * eY2 := by
    have hK12 : K.card * (K.card - 1) = 12 := by rw [hp4]
    have h2E' : 2 * G.edgeFinset.card = 12 + 2 * eKY + eY2 := by
      simpa [hK12, eKY, eY2, c, Y] using h2E
    omega
  exact p4_arith hd3 heKY_split heKY_le4 heY2_split hB_degY hE1B_le_prod hE1B_le_A1 h4E_eq

/-! ### Part 9: Case 3c — p = 3 -/

private lemma p3_no_edge_contra {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hfree : Is2K2Free G)
    (hd7 : 7 ≤ d)
    (Y A1 W R U3 : Finset V)
    (hY_eq : A1 ∪ W = Y) (hdisj_A1W : Disjoint A1 W)
    (hA1_eq : R ∪ U3 = A1) (hdisj_RU3 : Disjoint R U3)
    (hR_ind : ∀ u ∈ R, ∀ v ∈ R, ¬ G.Adj u v)
    (hU3_ind : ∀ u ∈ U3, ∀ v ∈ U3, ¬ G.Adj u v)
    (hc1 : ∀ v ∈ A1, (G.neighborFinset v ∩ Y).card ≤ d - 1)
    (hc2 : ∀ w ∈ W, (G.neighborFinset w ∩ Y).card ≤ d - 2)
    (heKY_le : A1.card + 2 * W.card ≤ 3 * (d - 2))
    (hW_lt : 2 * W.card < d - 6)
    (h4E : 4 * G.edgeFinset.card = 12 + 4 * (A1.card + 2 * W.card) +
      2 * ∑ y ∈ Y, (G.neighborFinset y ∩ Y).card)
    (hgt : 5 * d ^ 2 < 4 * G.edgeFinset.card) : False := by
  -- Apply theorem1 twice between R and U3
  obtain ⟨A3, hA3_sub, hA3_spec, hA3_cov⟩ :=
    bipartite_dom_subset G hfree R U3 hdisj_RU3 hR_ind hU3_ind
  obtain ⟨AR, hAR_sub, hAR_spec, hAR_cov⟩ :=
    bipartite_dom_subset G hfree U3 R hdisj_RU3.symm hU3_ind hR_ind
  have hA3_le : A3.card ≤ d - 1 := by
    rcases hA3_spec with rfl | ⟨a, haR, rfl⟩
    · simp
    · have haA1 : a ∈ A1 := by rw [← hA1_eq]; exact Finset.mem_union_left _ haR
      have hsub : G.neighborFinset a ∩ U3 ⊆ G.neighborFinset a ∩ Y :=
        Finset.inter_subset_inter_left (by rw [← hY_eq, ← hA1_eq]; intro z hz; exact Finset.mem_union_left _ (Finset.mem_union_right _ hz))
      exact le_trans (Finset.card_le_card hsub) (hc1 a haA1)
  have hAR_le : AR.card ≤ d - 1 := by
    rcases hAR_spec with rfl | ⟨b, hbU3, rfl⟩
    · simp
    · have hbA1 : b ∈ A1 := by rw [← hA1_eq]; exact Finset.mem_union_right _ hbU3
      have hsub : G.neighborFinset b ∩ R ⊆ G.neighborFinset b ∩ Y :=
        Finset.inter_subset_inter_left (by rw [← hY_eq, ← hA1_eq]; intro z hz; exact Finset.mem_union_left _ (Finset.mem_union_left _ hz))
      exact le_trans (Finset.card_le_card hsub) (hc1 b hbA1)
  have hdisj_AR_A3 : Disjoint AR A3 :=
    Finset.disjoint_of_subset_left hAR_sub (Finset.disjoint_of_subset_right hA3_sub hdisj_RU3)
  set S := AR ∪ A3
  have hS_sub_A1 : S ⊆ A1 := by
    rw [← hA1_eq]
    exact Finset.union_subset (hAR_sub.trans Finset.subset_union_left)
      (hA3_sub.trans Finset.subset_union_right)
  set U := A1 \ S
  have hdisj_SU : Disjoint S U := Finset.disjoint_sdiff
  have hunion_SU : S ∪ U = A1 := Finset.union_sdiff_of_subset hS_sub_A1
  -- Every u ∈ U has NO neighbors in A1, so |N(u) ∩ Y| ≤ |W|
  have hU_deg : ∀ u ∈ U, (G.neighborFinset u ∩ Y).card ≤ W.card := by
    intro u hu
    have hsub : G.neighborFinset u ∩ Y ⊆ W := by
      intro z hz
      simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz
      rw [← hY_eq, Finset.mem_union] at hz
      rcases hz.2 with hzA1 | hzW
      · exfalso
        simp only [U, S, Finset.mem_sdiff, Finset.mem_union, not_or] at hu
        rw [← hA1_eq, Finset.mem_union] at hu hzA1
        rcases hu.1 with huR | huU3 <;> rcases hzA1 with hzR | hzU3
        · exact hR_ind u huR z hzR hz.1
        · exact hu.2.1 (hAR_cov z hzU3 u huR (SimpleGraph.Adj.symm hz.1))
        · exact hu.2.2 (hA3_cov z hzR u huU3 (SimpleGraph.Adj.symm hz.1))
        · exact hU3_ind u huU3 z hzU3 hz.1
      · exact hzW
    exact Finset.card_le_card hsub
  -- Partition ∑_{y ∈ Y} d_Y(y) = ∑_{y ∈ S} + ∑_{y ∈ U} + ∑_{w ∈ W}
  have hsum_Y : ∑ y ∈ Y, (G.neighborFinset y ∩ Y).card ≤
      S.card * (d - 1) + U.card * W.card + W.card * (d - 2) := by
    have hpart : ∑ y ∈ Y, (G.neighborFinset y ∩ Y).card =
        ∑ y ∈ S, (G.neighborFinset y ∩ Y).card + ∑ u ∈ U, (G.neighborFinset u ∩ Y).card +
        ∑ w ∈ W, (G.neighborFinset w ∩ Y).card := by
      rw [← Finset.sum_union hdisj_SU, hunion_SU, ← Finset.sum_union hdisj_A1W, hY_eq]
    have h1 : ∑ y ∈ S, (G.neighborFinset y ∩ Y).card ≤ S.card * (d - 1) := by
      calc _ ≤ ∑ _y ∈ S, (d - 1) := Finset.sum_le_sum fun y hy => hc1 y (hS_sub_A1 hy)
        _ = S.card * (d - 1) := by simp
    have h2 : ∑ u ∈ U, (G.neighborFinset u ∩ Y).card ≤ U.card * W.card := by
      calc _ ≤ ∑ _u ∈ U, W.card := Finset.sum_le_sum fun u hu => hU_deg u hu
        _ = U.card * W.card := by simp
    have h3 : ∑ w ∈ W, (G.neighborFinset w ∩ Y).card ≤ W.card * (d - 2) := by
      calc _ ≤ ∑ _w ∈ W, (d - 2) := Finset.sum_le_sum fun w hw => hc2 w hw
        _ = W.card * (d - 2) := by simp
    omega
  have hA1_card : A1.card = S.card + U.card := by
    rw [← hunion_SU, Finset.card_union_of_disjoint hdisj_SU]
  have hS_le : S.card ≤ 2 * d - 2 := by
    rw [Finset.card_union_of_disjoint hdisj_AR_A3]; omega
  -- Exact sum-of-squares contradiction in ℤ
  have h4E_le : 4 * G.edgeFinset.card ≤
      12 + 4 * (3 * (d - 2)) + 2 * (S.card * (d - 1) + U.card * W.card + W.card * (d - 2)) := by
    omega
  have hU_le : U.card ≤ 3 * (d - 2) - S.card - 2 * W.card := by omega
  have hUW_le : U.card * W.card ≤ (3 * (d - 2) - S.card - 2 * W.card) * W.card :=
    Nat.mul_le_mul_right W.card hU_le
  have h4E_le2 : 4 * G.edgeFinset.card ≤
      12 + 4 * (3 * (d - 2)) +
      2 * (S.card * (d - 1) + (3 * (d - 2) - S.card - 2 * W.card) * W.card + W.card * (d - 2)) := by
    omega
  have hcontra : 5 * d ^ 2 <
      12 + 4 * (3 * (d - 2)) +
      2 * (S.card * (d - 1) + (3 * (d - 2) - S.card - 2 * W.card) * W.card + W.card * (d - 2)) :=
    lt_of_lt_of_le hgt h4E_le2
  zify [show 1 ≤ d by omega, show 2 ≤ d by omega, show 6 ≤ d by omega,
        show 2 ≤ 2 * d by omega, show S.card ≤ 3 * (d - 2) by omega,
        show 2 * W.card ≤ 3 * (d - 2) - S.card by omega] at hcontra hS_le hW_lt
  set x : ℤ := (W.card : ℤ)
  set y : ℤ := (2 * (d : ℤ) - 2) - (S.card : ℤ)
  have hy_nn : 0 ≤ y := by omega
  have hx_nn : 0 ≤ x := by positivity
  have hdx : 0 ≤ (d : ℤ) - x - 1 := by omega
  have hident : 5 * (d : ℤ) ^ 2 -
      (12 + 4 * (3 * ((d : ℤ) - 2)) +
       2 * ((S.card : ℤ) * ((d : ℤ) - 1) +
            (3 * ((d : ℤ) - 2) - (S.card : ℤ) - 2 * x) * x + x * ((d : ℤ) - 2))) =
      ((d : ℤ) - 2 * x - 2) ^ 2 + 4 + 4 * x + 2 * y * ((d : ℤ) - x - 1) := by
    have hS : (S.card : ℤ) = 2 * (d : ℤ) - 2 - y := by omega
    rw [hS]; ring
  have hpos : 0 < ((d : ℤ) - 2 * x - 2) ^ 2 + 4 + 4 * x + 2 * y * ((d : ℤ) - x - 1) := by
    have t1 : 0 ≤ ((d : ℤ) - 2 * x - 2) ^ 2 := sq_nonneg _
    have t2 : 0 ≤ 2 * y * ((d : ℤ) - x - 1) := by positivity
    linarith
  linarith

private lemma claim6_gen {V : Type*}
    (G : SimpleGraph V) (hfree : Is2K2Free G)
    (k3 u v w : V)
    (huv : G.Adj u v) (hwk3 : G.Adj w k3)
    (hu_ne_w : u ≠ w) (hv_ne_w : v ≠ w)
    (hu_ne_k3 : u ≠ k3) (hv_ne_k3 : v ≠ k3)
    (huk3 : ¬ G.Adj u k3) (hvk3 : ¬ G.Adj v k3) :
    G.Adj u w ∨ G.Adj v w := by
  rcases hfree u v w k3 huv hwk3 with rfl | rfl | rfl | rfl | h | h | h | h
  · exact absurd rfl hu_ne_w
  · exact absurd rfl hu_ne_k3
  · exact absurd rfl hv_ne_w
  · exact absurd rfl hv_ne_k3
  · exact Or.inl h
  · exact absurd h huk3
  · exact Or.inr h
  · exact absurd h hvk3

private lemma nonadj_same_nbrs {V : Type*}
    (G : SimpleGraph V) (hfree : Is2K2Free G)
    (k1 k2 u1 u2 w3 : V)
    (hu1k1 : G.Adj u1 k1) (hu2k2 : G.Adj u2 k2)
    (hnu : ¬ G.Adj u1 u2)
    (hdisj : u1 ≠ u2 ∧ u1 ≠ w3 ∧ u2 ≠ w3 ∧ k1 ≠ u2 ∧ k1 ≠ w3 ∧ k2 ≠ u1 ∧ k2 ≠ w3)
    (hk1u2 : ¬ G.Adj k1 u2) (hk1w3 : ¬ G.Adj k1 w3)
    (hk2u1 : ¬ G.Adj k2 u1) (hk2w3 : ¬ G.Adj k2 w3) :
    G.Adj u1 w3 ↔ G.Adj u2 w3 := by
  constructor
  · intro hu1w3
    rcases hfree u2 k2 u1 w3 hu2k2 hu1w3 with rfl | rfl | rfl | rfl | h | h | h | h
    · exact absurd rfl hdisj.1.symm
    · exact absurd rfl hdisj.2.2.1
    · exact absurd rfl hdisj.2.2.2.2.2.1
    · exact absurd rfl hdisj.2.2.2.2.2.2
    · exact absurd (SimpleGraph.Adj.symm h) hnu
    · exact h
    · exact absurd h hk2u1
    · exact absurd h hk2w3
  · intro hu2w3
    rcases hfree u1 k1 u2 w3 hu1k1 hu2w3 with rfl | rfl | rfl | rfl | h | h | h | h
    · exact absurd rfl hdisj.1
    · exact absurd rfl hdisj.2.1
    · exact absurd rfl hdisj.2.2.2.1
    · exact absurd rfl hdisj.2.2.2.2.1
    · exact absurd h hnu
    · exact h
    · exact absurd h hk1u2
    · exact absurd h hk1w3

private lemma ne_of_disjoint_left {α : Type*} {s t : Finset α} {a b : α}
    (h : Disjoint s t) (ha : a ∈ s) (hb : b ∈ t) : a ≠ b :=
  fun heq => Finset.disjoint_left.mp h ha (heq ▸ hb)

private lemma ne_of_disjoint_right {α : Type*} {s t : Finset α} {a b : α}
    (h : Disjoint s t) (ha : a ∈ t) (hb : b ∈ s) : a ≠ b :=
  fun heq => Finset.disjoint_right.mp h ha (heq ▸ hb)

private lemma p3_sum_contra1 {d x1 x2 x3 a : ℕ}
    (hd : 7 ≤ d) (hgt : 2 * d + 1 ≤ a) (hsum : a = x1 + x2 + x3)
    (hx1 : x1 ≤ d - 2) (h : x2 + x3 ≤ d - 1) : False := by omega

private lemma p3_pure_contra {d x1 x2 x3 m1 m2 a : ℕ}
    (hd : 7 ≤ d) (hgt : 2 * d + 1 ≤ a) (hsum : a = x1 + x2 + x3)
    (h1 : x3 + m2 ≤ d - 1) (h2 : x2 + m1 ≤ d - 1) (hle : x1 ≤ m1 + m2) : False := by omega

private lemma p3_pos_of_bound {d x1 x2 x3 a : ℕ}
    (hd : 7 ≤ d) (hgt : 2 * d + 1 ≤ a) (hsum : a = x1 + x2 + x3)
    (hx2 : x2 ≤ d - 2) (hx3 : x3 ≤ d - 2) : 0 < x1 := by omega

private lemma case_p_eq_3 {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hfree : Is2K2Free G) (hdeg : ∀ v, G.degree v ≤ d)
    (K : Finset V) (hKcl : IsFinsetClique G K) (hp3 : K.card = 3)
    (hKmax : ∀ K' : Finset V, IsFinsetClique G K' → K'.card ≤ K.card)
    (hdom : ∀ v : V, v ∉ K → ∃ k ∈ K, G.Adj v k) :
    4 * G.edgeFinset.card ≤ 5 * d ^ 2 := by
  by_contra hgt
  push Not at hgt
  set Y := Finset.univ \ K
  let c : V → ℕ := fun y => (G.neighborFinset y ∩ K).card
  set eKY := ∑ y ∈ Y, c y
  set eY2 := ∑ y ∈ Y, (G.neighborFinset y ∩ Y).card
  obtain ⟨h2E, heKY_le, hdegY⟩ := clique_decomp_identities G hdeg K hKcl
  have hd2 : 2 ≤ d := by
    obtain ⟨k, hk⟩ := Finset.card_pos.mp (by omega : 0 < K.card)
    have hsub : K.erase k ⊆ G.neighborFinset k := by
      intro x hx
      rw [SimpleGraph.mem_neighborFinset]
      exact hKcl k hk x (Finset.mem_of_mem_erase hx) (Finset.ne_of_mem_erase hx).symm
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hk, SimpleGraph.card_neighborFinset_eq_degree] at hcard
    have := hdeg k
    omega
  have heKY_le' : eKY ≤ 3 * (d - 2) := by
    have : d + 1 - 3 = d - 2 := by omega
    simpa [hp3, this] using heKY_le
  -- Every y ∈ Y has c y = 1 or c y = 2
  have hc_range : ∀ y ∈ Y, c y = 1 ∨ c y = 2 := by
    intro y hy
    have hyK : y ∉ K := (Finset.mem_sdiff.mp hy).2
    have hge1 : 1 ≤ c y := by
      obtain ⟨k, hkK, hyk⟩ := hdom y hyK
      exact Finset.card_pos.mpr ⟨k, Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset G y k).mpr hyk, hkK⟩⟩
    have hle2 : c y ≤ 2 := by
      by_contra hgt2
      push Not at hgt2
      have hle3 : c y ≤ 3 := le_trans (Finset.card_le_card Finset.inter_subset_right) (by omega)
      have hceq : c y = 3 := by omega
      have hsub : G.neighborFinset y ∩ K = K :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by dsimp only [c] at hceq; omega)
      have hcl' : IsFinsetClique G (insert y K) := by
        intro a ha b hb hab
        simp only [Finset.mem_insert] at ha hb
        rcases ha with ha | ha <;> rcases hb with hb | hb
        · exact absurd (ha.trans hb.symm) hab
        · rw [ha]; have : b ∈ G.neighborFinset y ∩ K := hsub.symm ▸ hb
          exact (SimpleGraph.mem_neighborFinset G y b).mp (Finset.mem_inter.mp this).1
        · rw [hb]; have : a ∈ G.neighborFinset y ∩ K := hsub.symm ▸ ha
          exact SimpleGraph.Adj.symm ((SimpleGraph.mem_neighborFinset G y a).mp (Finset.mem_inter.mp this).1)
        · exact hKcl a ha b hb hab
      have := hKmax (insert y K) hcl'
      rw [Finset.card_insert_of_notMem hyK] at this
      omega
    omega
  set A1 := Y.filter (fun y => c y = 1)
  set W := Y.filter (fun y => c y = 2)
  have hdisj_A1W : Disjoint A1 W := by
    rw [Finset.disjoint_left]; intro y h1 h2
    simp only [A1, W, Finset.mem_filter] at h1 h2; omega
  have hunion_A1W : A1 ∪ W = Y := by
    ext y; simp only [Finset.mem_union, A1, W, Finset.mem_filter]
    constructor
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩); exact hy; exact hy
    · intro hy; rcases hc_range y hy with h | h; exact Or.inl ⟨hy, h⟩; exact Or.inr ⟨hy, h⟩
  have hY_card : Y.card = A1.card + W.card := by
    rw [← hunion_A1W, Finset.card_union_of_disjoint hdisj_A1W]
  have heKY_eq : eKY = A1.card + 2 * W.card := by
    have : eKY = ∑ y ∈ A1, c y + ∑ y ∈ W, c y := by
      rw [← Finset.sum_union hdisj_A1W, hunion_A1W]
    rw [this]
    have h1 : ∑ y ∈ A1, c y = A1.card := by
      calc _ = ∑ _y ∈ A1, 1 := Finset.sum_congr rfl fun y hy => (Finset.mem_filter.mp hy).2
        _ = A1.card := by simp
    have h2 : ∑ y ∈ W, c y = 2 * W.card := by
      calc _ = ∑ _y ∈ W, 2 := Finset.sum_congr rfl fun y hy => (Finset.mem_filter.mp hy).2
        _ = 2 * W.card := by simp [mul_comm]
    rw [h1, h2]
  have h4E_eq : 4 * G.edgeFinset.card = 12 + 4 * (A1.card + 2 * W.card) + 2 * eY2 := by
    have hK6 : K.card * (K.card - 1) = 6 := by rw [hp3]
    have h2E' : 2 * G.edgeFinset.card = 6 + 2 * eKY + eY2 := by
      simpa [hK6, eKY, eY2, c, Y] using h2E
    omega
  -- Claim 1: 5 * d < 2 * Y.card + 6
  have heY2_le_dY : eY2 + eKY ≤ d * Y.card := by
    have : ∑ y ∈ Y, (c y + (G.neighborFinset y ∩ Y).card) ≤ ∑ _y ∈ Y, d :=
      Finset.sum_le_sum fun y hy => by rw [hdegY y hy]; exact hdeg y
    rw [Finset.sum_add_distrib] at this
    have hsum : eKY + eY2 ≤ d * Y.card := by simpa [eKY, eY2, mul_comm] using this
    omega
  have hclaim1 : 5 * d < 2 * Y.card + 6 := by
    have h1 : 4 * G.edgeFinset.card ≤ 12 + 2 * eKY + 2 * d * Y.card := by
      have hmul2 : 2 * (eY2 + eKY) ≤ 2 * (d * Y.card) := Nat.mul_le_mul_left 2 heY2_le_dY
      have hassoc : 2 * (d * Y.card) = 2 * d * Y.card := by ring
      linarith
    have h2 : 5 * d ^ 2 < 2 * d * Y.card + 6 * d := by
      have : 2 * eKY ≤ 6 * (d - 2) := by omega
      have : 12 + 6 * (d - 2) = 6 * d := by omega
      linarith
    have h3 : d * (5 * d) < d * (2 * Y.card + 6) := by linarith
    exact Nat.lt_of_mul_lt_mul_left h3
  -- Claim 3: 2 * W.card < d - 6, hence 7 ≤ d and 2 * d + 1 ≤ A1.card
  have hclaim3 : 2 * W.card < d - 6 := by omega
  have hd7 : 7 ≤ d := by omega
  have hA1_gt : 2 * d + 1 ≤ A1.card := by omega
  -- Enumerate K = {k1, k2, k3}
  obtain ⟨k1, k2, k3, hk12, hk13, hk23, hK_eq⟩ := Finset.card_eq_three.mp hp3
  have hk1K : k1 ∈ K := by rw [hK_eq]; simp
  have hk2K : k2 ∈ K := by rw [hK_eq]; simp
  have hk3K : k3 ∈ K := by rw [hK_eq]; simp
  -- Partition A1 into X1, X2, X3
  set X1 := A1.filter (fun u => G.Adj u k1)
  set X2 := A1.filter (fun u => G.Adj u k2)
  set X3 := A1.filter (fun u => G.Adj u k3)
  have hX_unique : ∀ u ∈ A1,
      (G.Adj u k1 ∧ ¬ G.Adj u k2 ∧ ¬ G.Adj u k3) ∨
      (¬ G.Adj u k1 ∧ G.Adj u k2 ∧ ¬ G.Adj u k3) ∨
      (¬ G.Adj u k1 ∧ ¬ G.Adj u k2 ∧ G.Adj u k3) := by
    intro u hu
    have hcu : (G.neighborFinset u ∩ K).card = 1 := (Finset.mem_filter.mp hu).2
    obtain ⟨k, hk_eq⟩ := Finset.card_eq_one.mp hcu
    have hk_mem : k ∈ G.neighborFinset u ∩ K := by rw [hk_eq]; simp
    have hmem_iff : ∀ x ∈ K, G.Adj u x ↔ x = k := by
      intro x hxK
      constructor
      · intro hux
        have : x ∈ G.neighborFinset u ∩ K := Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset G u x).mpr hux, hxK⟩
        rw [hk_eq, Finset.mem_singleton] at this
        exact this
      · intro hx
        rw [hx]
        exact (SimpleGraph.mem_neighborFinset G u k).mp (Finset.mem_inter.mp hk_mem).1
    have hkK : k ∈ K := (Finset.mem_inter.mp hk_mem).2
    rw [hK_eq] at hkK
    simp only [Finset.mem_insert, Finset.mem_singleton] at hkK
    rcases hkK with h | h | h
    · rw [h] at hmem_iff
      exact Or.inl ⟨(hmem_iff k1 hk1K).mpr rfl,
        fun h2 => hk12.symm ((hmem_iff k2 hk2K).mp h2),
        fun h3 => hk13.symm ((hmem_iff k3 hk3K).mp h3)⟩
    · rw [h] at hmem_iff
      exact Or.inr (Or.inl ⟨fun h1 => hk12 ((hmem_iff k1 hk1K).mp h1),
        (hmem_iff k2 hk2K).mpr rfl,
        fun h3 => hk23.symm ((hmem_iff k3 hk3K).mp h3)⟩)
    · rw [h] at hmem_iff
      exact Or.inr (Or.inr ⟨fun h1 => hk13 ((hmem_iff k1 hk1K).mp h1),
        fun h2 => hk23 ((hmem_iff k2 hk2K).mp h2),
        (hmem_iff k3 hk3K).mpr rfl⟩)
  have hdisj12 : Disjoint X1 X2 := by
    rw [Finset.disjoint_left]; intro u h1 h2
    simp only [X1, X2, Finset.mem_filter] at h1 h2
    rcases hX_unique u h1.1 with ⟨_, h, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact h h2.2
    · exact h h1.2
    · exact h h1.2
  have hdisj13 : Disjoint X1 X3 := by
    rw [Finset.disjoint_left]; intro u h1 h3
    simp only [X1, X3, Finset.mem_filter] at h1 h3
    rcases hX_unique u h1.1 with ⟨_, _, h⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩
    · exact h h3.2
    · exact h h1.2
    · exact h h1.2
  have hdisj23 : Disjoint X2 X3 := by
    rw [Finset.disjoint_left]; intro u h2 h3
    simp only [X2, X3, Finset.mem_filter] at h2 h3
    rcases hX_unique u h2.1 with ⟨_, h, _⟩ | ⟨_, _, h⟩ | ⟨_, h, _⟩
    · exact h h2.2
    · exact h h3.2
    · exact h h2.2
  have hunion123 : X1 ∪ X2 ∪ X3 = A1 := by
    ext u
    simp only [Finset.mem_union, X1, X2, X3, Finset.mem_filter]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩); exact h; exact h; exact h
    · intro hu
      rcases hX_unique u hu with ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨_, _, h⟩
      · exact Or.inl (Or.inl ⟨hu, h⟩)
      · exact Or.inl (Or.inr ⟨hu, h⟩)
      · exact Or.inr ⟨hu, h⟩
  have hA1_sum : A1.card = X1.card + X2.card + X3.card := by
    rw [← hunion123, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩),
        Finset.card_union_of_disjoint hdisj12]
  -- Each Xi has size ≤ d - 2
  have hXi_le : ∀ (k : V) (hk : k ∈ K) (X : Finset V),
      (∀ u ∈ X, u ∈ Y ∧ G.Adj u k) → X.card ≤ d - 2 := by
    intro k hk X hX
    have hsub : X ⊆ G.neighborFinset k ∩ Y := by
      intro u hu
      exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G k u).mpr (SimpleGraph.Adj.symm (hX u hu).2), (hX u hu).1⟩
    have hcard := Finset.card_le_card hsub
    have hKdeg : (G.neighborFinset k ∩ K).card = 2 := by
      have : G.neighborFinset k ∩ K = K.erase k := by
        ext x; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_erase]
        exact ⟨fun ⟨hadj, hxK⟩ => ⟨(G.ne_of_adj hadj).symm, hxK⟩,
               fun ⟨hne, hxK⟩ => ⟨hKcl k hk x hxK hne.symm, hxK⟩⟩
      rw [this, Finset.card_erase_of_mem hk, hp3]
    have hsplit : (G.neighborFinset k ∩ K).card + (G.neighborFinset k ∩ Y).card = G.degree k := by
      rw [← Finset.card_union_of_disjoint (Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right Finset.disjoint_sdiff)),
        ← Finset.inter_union_distrib_left, Finset.union_sdiff_of_subset (Finset.subset_univ K),
        Finset.inter_univ, SimpleGraph.card_neighborFinset_eq_degree]
    have hdk := hdeg k
    omega
  have hX1_le : X1.card ≤ d - 2 := hXi_le k1 hk1K X1 fun u hu =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1, (Finset.mem_filter.mp hu).2⟩
  have hX2_le : X2.card ≤ d - 2 := hXi_le k2 hk2K X2 fun u hu =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1, (Finset.mem_filter.mp hu).2⟩
  have hX3_le : X3.card ≤ d - 2 := hXi_le k3 hk3K X3 fun u hu =>
    ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1, (Finset.mem_filter.mp hu).2⟩
  -- Each Xi is independent
  have hXi_ind : ∀ (ka kb : V) (hka : ka ∈ K) (hkb : kb ∈ K) (hneq : ka ≠ kb) (X : Finset V),
      (∀ u ∈ X, u ∉ K ∧ ¬ G.Adj u ka ∧ ¬ G.Adj u kb) →
      ∀ u ∈ X, ∀ v ∈ X, ¬ G.Adj u v := by
    intro ka kb hka hkb hneq X hX u hu v hv huv
    rcases hfree u v ka kb huv (hKcl ka hka kb hkb hneq) with
      rfl | rfl | rfl | rfl | h | h | h | h
    · exact (hX u hu).1 hka
    · exact (hX u hu).1 hkb
    · exact (hX v hv).1 hka
    · exact (hX v hv).1 hkb
    · exact (hX u hu).2.1 h
    · exact (hX u hu).2.2 h
    · exact (hX v hv).2.1 h
    · exact (hX v hv).2.2 h
  have hX1_props : ∀ u ∈ X1, u ∉ K ∧ G.Adj u k1 ∧ ¬ G.Adj u k2 ∧ ¬ G.Adj u k3 := by
    intro u hu
    simp only [X1, Finset.mem_filter] at hu
    have huK : u ∉ K := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu.1).1).2
    rcases hX_unique u hu.1 with ⟨h1, h2, h3⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
    · exact ⟨huK, h1, h2, h3⟩
    · exact absurd hu.2 h1
    · exact absurd hu.2 h1
  have hX2_props : ∀ u ∈ X2, u ∉ K ∧ ¬ G.Adj u k1 ∧ G.Adj u k2 ∧ ¬ G.Adj u k3 := by
    intro u hu
    simp only [X2, Finset.mem_filter] at hu
    have huK : u ∉ K := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu.1).1).2
    rcases hX_unique u hu.1 with ⟨_, h2, _⟩ | ⟨h1, h2, h3⟩ | ⟨_, h2, _⟩
    · exact absurd hu.2 h2
    · exact ⟨huK, h1, h2, h3⟩
    · exact absurd hu.2 h2
  have hX3_props : ∀ u ∈ X3, u ∉ K ∧ ¬ G.Adj u k1 ∧ ¬ G.Adj u k2 ∧ G.Adj u k3 := by
    intro u hu
    simp only [X3, Finset.mem_filter] at hu
    have huK : u ∉ K := (Finset.mem_sdiff.mp (Finset.mem_filter.mp hu.1).1).2
    rcases hX_unique u hu.1 with ⟨_, _, h3⟩ | ⟨_, _, h3⟩ | ⟨h1, h2, h3⟩
    · exact absurd hu.2 h3
    · exact absurd hu.2 h3
    · exact ⟨huK, h1, h2, h3⟩
  have hX1_ind : ∀ u ∈ X1, ∀ v ∈ X1, ¬ G.Adj u v :=
    hXi_ind k2 k3 hk2K hk3K hk23 X1 fun u hu => ⟨(hX1_props u hu).1, (hX1_props u hu).2.2.1, (hX1_props u hu).2.2.2⟩
  have hX2_ind : ∀ u ∈ X2, ∀ v ∈ X2, ¬ G.Adj u v :=
    hXi_ind k1 k3 hk1K hk3K hk13 X2 fun u hu => ⟨(hX2_props u hu).1, (hX2_props u hu).2.1, (hX2_props u hu).2.2.2⟩
  have hX3_ind : ∀ u ∈ X3, ∀ v ∈ X3, ¬ G.Adj u v :=
    hXi_ind k1 k2 hk1K hk2K hk12 X3 fun u hu => ⟨(hX3_props u hu).1, (hX3_props u hu).2.1, (hX3_props u hu).2.2.1⟩
  have hc1_bound : ∀ v ∈ A1, (G.neighborFinset v ∩ Y).card ≤ d - 1 := by
    intro v hv
    have hvY : v ∈ Y := (Finset.mem_filter.mp hv).1
    have hcv : c v = 1 := (Finset.mem_filter.mp hv).2
    have h1 : c v + (G.neighborFinset v ∩ Y).card = G.degree v := hdegY v hvY
    have h2 := hdeg v
    omega
  have hc2_bound : ∀ w ∈ W, (G.neighborFinset w ∩ Y).card ≤ d - 2 := by
    intro w hw
    have hwY : w ∈ Y := (Finset.mem_filter.mp hw).1
    have hcw : c w = 2 := (Finset.mem_filter.mp hw).2
    have h1 : c w + (G.neighborFinset w ∩ Y).card = G.degree w := hdegY w hwY
    have h2 := hdeg w
    omega
  -- By Claim 5 (p3_no_edge_contra), there is an edge between X1 and X2
  have hex_edge12 : ∃ u ∈ X1, ∃ v ∈ X2, G.Adj u v := by
    by_contra hno
    push Not at hno
    have hR_ind : ∀ u ∈ X1 ∪ X2, ∀ v ∈ X1 ∪ X2, ¬ G.Adj u v := by
      intro u hu v hv huv
      simp only [Finset.mem_union] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact hX1_ind u hu v hv huv
      · exact hno u hu v hv huv
      · exact hno v hv u hu (SimpleGraph.Adj.symm huv)
      · exact hX2_ind u hu v hv huv
    exact p3_no_edge_contra G hfree hd7 Y A1 W (X1 ∪ X2) X3
      hunion_A1W hdisj_A1W hunion123 (Finset.disjoint_union_left.mpr ⟨hdisj13, hdisj23⟩)
      hR_ind hX3_ind hc1_bound hc2_bound (by omega) hclaim3 h4E_eq hgt
  -- Helper: any vertex u ∈ A1 adjacent to all of two parts contradicts hA1_gt
  have hno_univ : ∀ (u : V) (hu : u ∈ A1) (Xa Xb : Finset V),
      Disjoint Xa Xb → Xa ⊆ Y → Xb ⊆ Y →
      (∀ x ∈ Xa, G.Adj u x) → (∀ x ∈ Xb, G.Adj u x) → Xa.card + Xb.card ≤ d - 1 := by
    intro u hu Xa Xb hdisj hXa hXb h1 h2
    have hsub : Xa ∪ Xb ⊆ G.neighborFinset u ∩ Y := by
      intro x hx
      rw [Finset.mem_union] at hx
      rcases hx with hx | hx
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u x).mpr (h1 x hx), hXa hx⟩
      · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset G u x).mpr (h2 x hx), hXb hx⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_union_of_disjoint hdisj] at this
    exact le_trans this (hc1_bound u hu)
  have hX1_sub_Y : X1 ⊆ Y := fun u hu => (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
  have hX2_sub_Y : X2 ⊆ Y := fun u hu => (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
  have hX3_sub_Y : X3 ⊆ Y := fun u hu => (Finset.mem_filter.mp (Finset.mem_filter.mp hu).1).1
  -- No independent triple (u1, u2, u3) ∈ X1 × X2 × X3 exists!
  have hno_indep_triple : ∀ u1 ∈ X1, ∀ u2 ∈ X2, ∀ u3 ∈ X3,
      ¬ (¬ G.Adj u1 u2 ∧ ¬ G.Adj u2 u3 ∧ ¬ G.Adj u1 u3) := by
    intro u1 hu1 u2 hu2 u3 hu3 ⟨h12, h23, h13⟩
    -- Pick edge (a, b) between X1 and X2; by claim6, u3 is adj to a or b
    obtain ⟨a, ha1, b, hb2, hab⟩ := hex_edge12
    have hau3_or_bu3 : G.Adj a u3 ∨ G.Adj b u3 :=
      claim6_gen G hfree k3 a b u3 hab (hX3_props u3 hu3).2.2.2
        (ne_of_disjoint_left hdisj13 ha1 hu3)
        (ne_of_disjoint_left hdisj23 hb2 hu3)
        (fun h => (hX1_props a ha1).1 (h ▸ hk3K))
        (fun h => (hX2_props b hb2).1 (h ▸ hk3K))
        (hX1_props a ha1).2.2.2 (hX2_props b hb2).2.2.2
    -- Helper for same-neighborhood symmetry
    have hsym12 : ∀ w3 ∈ X3, G.Adj u1 w3 ↔ G.Adj u2 w3 := fun w3 hw3 =>
      nonadj_same_nbrs G hfree k1 k2 u1 u2 w3 (hX1_props u1 hu1).2.1 (hX2_props u2 hu2).2.2.1 h12
        ⟨ne_of_disjoint_left hdisj12 hu1 hu2, ne_of_disjoint_left hdisj13 hu1 hw3,
         ne_of_disjoint_left hdisj23 hu2 hw3,
         fun h => (hX2_props u2 hu2).1 (h ▸ hk1K), fun h => (hX3_props w3 hw3).1 (h ▸ hk1K),
         fun h => (hX1_props u1 hu1).1 (h ▸ hk2K), fun h => (hX3_props w3 hw3).1 (h ▸ hk2K)⟩
        (fun h => (hX2_props u2 hu2).2.1 (SimpleGraph.Adj.symm h)) (fun h => (hX3_props w3 hw3).2.1 (SimpleGraph.Adj.symm h))
        (fun h => (hX1_props u1 hu1).2.2.1 (SimpleGraph.Adj.symm h)) (fun h => (hX3_props w3 hw3).2.2.1 (SimpleGraph.Adj.symm h))
    have hsym13 : ∀ w2 ∈ X2, G.Adj u1 w2 ↔ G.Adj u3 w2 := fun w2 hw2 =>
      nonadj_same_nbrs G hfree k1 k3 u1 u3 w2 (hX1_props u1 hu1).2.1 (hX3_props u3 hu3).2.2.2 h13
        ⟨ne_of_disjoint_left hdisj13 hu1 hu3, ne_of_disjoint_left hdisj12 hu1 hw2,
         ne_of_disjoint_right hdisj23 hu3 hw2,
         fun h => (hX3_props u3 hu3).1 (h ▸ hk1K), fun h => (hX2_props w2 hw2).1 (h ▸ hk1K),
         fun h => (hX1_props u1 hu1).1 (h ▸ hk3K), fun h => (hX2_props w2 hw2).1 (h ▸ hk3K)⟩
        (fun h => (hX3_props u3 hu3).2.1 (SimpleGraph.Adj.symm h)) (fun h => (hX2_props w2 hw2).2.1 (SimpleGraph.Adj.symm h))
        (fun h => (hX1_props u1 hu1).2.2.2 (SimpleGraph.Adj.symm h)) (fun h => (hX2_props w2 hw2).2.2.2 (SimpleGraph.Adj.symm h))
    have hsym23 : ∀ w1 ∈ X1, G.Adj u2 w1 ↔ G.Adj u3 w1 := fun w1 hw1 =>
      nonadj_same_nbrs G hfree k2 k3 u2 u3 w1 (hX2_props u2 hu2).2.2.1 (hX3_props u3 hu3).2.2.2 h23
        ⟨ne_of_disjoint_left hdisj23 hu2 hu3, ne_of_disjoint_right hdisj12 hu2 hw1,
         ne_of_disjoint_right hdisj13 hu3 hw1,
         fun h => (hX3_props u3 hu3).1 (h ▸ hk2K), fun h => (hX1_props w1 hw1).1 (h ▸ hk2K),
         fun h => (hX2_props u2 hu2).1 (h ▸ hk3K), fun h => (hX1_props w1 hw1).1 (h ▸ hk3K)⟩
        (fun h => (hX3_props u3 hu3).2.2.1 (SimpleGraph.Adj.symm h)) (fun h => (hX1_props w1 hw1).2.2.1 (SimpleGraph.Adj.symm h))
        (fun h => (hX2_props u2 hu2).2.2.2 (SimpleGraph.Adj.symm h)) (fun h => (hX1_props w1 hw1).2.2.2 (SimpleGraph.Adj.symm h))
    rcases hau3_or_bu3 with hau3 | hbu3
    · -- a ∈ X1 is adjacent to u3 (hence u2); show a is adj to ALL of X2 and X3!
      have hau2 : G.Adj a u2 := SimpleGraph.Adj.symm ((hsym23 a ha1).mpr (SimpleGraph.Adj.symm hau3))
      have ha_X2 : ∀ v2 ∈ X2, G.Adj a v2 := by
        intro v2 hv2
        by_cases hv2u3 : G.Adj v2 u3
        · have hv2u1 : G.Adj v2 u1 := SimpleGraph.Adj.symm ((hsym13 v2 hv2).mpr (SimpleGraph.Adj.symm hv2u3))
          rcases hfree a u2 v2 u1 hau2 hv2u1 with rfl | rfl | rfl | rfl | h | h | h | h
          · exact absurd hv2 (Finset.disjoint_left.mp hdisj12 ha1)
          · exact absurd hau2 h12
          · exact absurd hv2u1 (fun h => h12 (SimpleGraph.Adj.symm h))
          · exact absurd hu1 (Finset.disjoint_right.mp hdisj12 hu2)
          · exact h
          · exact absurd h (hX1_ind a ha1 u1 hu1)
          · exact absurd h (hX2_ind u2 hu2 v2 hv2)
          · exact absurd (SimpleGraph.Adj.symm h) h12
        · exact SimpleGraph.Adj.symm ((nonadj_same_nbrs G hfree k2 k3 v2 u3 a
            (hX2_props v2 hv2).2.2.1 (hX3_props u3 hu3).2.2.2 hv2u3
            ⟨ne_of_disjoint_left hdisj23 hv2 hu3, ne_of_disjoint_right hdisj12 hv2 ha1,
             ne_of_disjoint_right hdisj13 hu3 ha1,
             fun h => (hX3_props u3 hu3).1 (h ▸ hk2K), fun h => (hX1_props a ha1).1 (h ▸ hk2K),
             fun h => (hX2_props v2 hv2).1 (h ▸ hk3K), fun h => (hX1_props a ha1).1 (h ▸ hk3K)⟩
            (fun h => (hX3_props u3 hu3).2.2.1 (SimpleGraph.Adj.symm h)) (fun h => (hX1_props a ha1).2.2.1 (SimpleGraph.Adj.symm h))
            (fun h => (hX2_props v2 hv2).2.2.2 (SimpleGraph.Adj.symm h)) (fun h => (hX1_props a ha1).2.2.2 (SimpleGraph.Adj.symm h))).mpr (SimpleGraph.Adj.symm hau3))
      have ha_X3 : ∀ v3 ∈ X3, G.Adj a v3 := by
        intro v3 hv3
        by_cases hv3u2 : G.Adj v3 u2
        · have hv3u1 : G.Adj v3 u1 := SimpleGraph.Adj.symm ((hsym12 v3 hv3).mpr (SimpleGraph.Adj.symm hv3u2))
          rcases hfree a u3 v3 u1 hau3 hv3u1 with rfl | rfl | rfl | rfl | h | h | h | h
          · exact absurd hv3 (Finset.disjoint_left.mp hdisj13 ha1)
          · exact absurd hau3 h13
          · exact absurd hv3u1 (fun h => h13 (SimpleGraph.Adj.symm h))
          · exact absurd hu1 (Finset.disjoint_right.mp hdisj13 hu3)
          · exact h
          · exact absurd h (hX1_ind a ha1 u1 hu1)
          · exact absurd h (hX3_ind u3 hu3 v3 hv3)
          · exact absurd (SimpleGraph.Adj.symm h) h13
        · exact SimpleGraph.Adj.symm ((nonadj_same_nbrs G hfree k3 k2 v3 u2 a
            (hX3_props v3 hv3).2.2.2 (hX2_props u2 hu2).2.2.1 hv3u2
            ⟨ne_of_disjoint_right hdisj23 hv3 hu2, ne_of_disjoint_right hdisj13 hv3 ha1,
             ne_of_disjoint_right hdisj12 hu2 ha1,
             fun h => (hX2_props u2 hu2).1 (h ▸ hk3K), fun h => (hX1_props a ha1).1 (h ▸ hk3K),
             fun h => (hX3_props v3 hv3).1 (h ▸ hk2K), fun h => (hX1_props a ha1).1 (h ▸ hk2K)⟩
            (fun h => (hX2_props u2 hu2).2.2.2 (SimpleGraph.Adj.symm h)) (fun h => (hX1_props a ha1).2.2.2 (SimpleGraph.Adj.symm h))
            (fun h => (hX3_props v3 hv3).2.2.1 (SimpleGraph.Adj.symm h)) (fun h => (hX1_props a ha1).2.2.1 (SimpleGraph.Adj.symm h))).mpr (SimpleGraph.Adj.symm hau2))
      exact p3_sum_contra1 hd7 hA1_gt hA1_sum hX1_le (hno_univ a (Finset.mem_filter.mp ha1).1 X2 X3 hdisj23 hX2_sub_Y hX3_sub_Y ha_X2 ha_X3)
    · -- b ∈ X2 is adjacent to u3 (hence u1); show b is adj to ALL of X1 and X3!
      have hbu1 : G.Adj b u1 := SimpleGraph.Adj.symm ((hsym13 b hb2).mpr (SimpleGraph.Adj.symm hbu3))
      have hb_X1 : ∀ v1 ∈ X1, G.Adj b v1 := by
        intro v1 hv1
        by_cases hv1u3 : G.Adj v1 u3
        · have hv1u2 : G.Adj v1 u2 := SimpleGraph.Adj.symm ((hsym23 v1 hv1).mpr (SimpleGraph.Adj.symm hv1u3))
          rcases hfree b u1 v1 u2 hbu1 hv1u2 with rfl | rfl | rfl | rfl | h | h | h | h
          · exact absurd hv1 (Finset.disjoint_right.mp hdisj12 hb2)
          · exact absurd (SimpleGraph.Adj.symm hbu1) h12
          · exact absurd hv1u2 (fun h => h12 h)
          · exact absurd hu2 (Finset.disjoint_left.mp hdisj12 hu1)
          · exact h
          · exact absurd h (hX2_ind b hb2 u2 hu2)
          · exact absurd h (hX1_ind u1 hu1 v1 hv1)
          · exact absurd h h12
        · exact SimpleGraph.Adj.symm ((nonadj_same_nbrs G hfree k1 k3 v1 u3 b
            (hX1_props v1 hv1).2.1 (hX3_props u3 hu3).2.2.2 hv1u3
            ⟨ne_of_disjoint_left hdisj13 hv1 hu3, ne_of_disjoint_left hdisj12 hv1 hb2,
             ne_of_disjoint_right hdisj23 hu3 hb2,
             fun h => (hX3_props u3 hu3).1 (h ▸ hk1K), fun h => (hX2_props b hb2).1 (h ▸ hk1K),
             fun h => (hX1_props v1 hv1).1 (h ▸ hk3K), fun h => (hX2_props b hb2).1 (h ▸ hk3K)⟩
            (fun h => (hX3_props u3 hu3).2.1 (SimpleGraph.Adj.symm h)) (fun h => (hX2_props b hb2).2.1 (SimpleGraph.Adj.symm h))
            (fun h => (hX1_props v1 hv1).2.2.2 (SimpleGraph.Adj.symm h)) (fun h => (hX2_props b hb2).2.2.2 (SimpleGraph.Adj.symm h))).mpr (SimpleGraph.Adj.symm hbu3))
      have hb_X3 : ∀ v3 ∈ X3, G.Adj b v3 := by
        intro v3 hv3
        by_cases hv3u1 : G.Adj v3 u1
        · have hv3u2 : G.Adj v3 u2 := SimpleGraph.Adj.symm ((hsym12 v3 hv3).mp (SimpleGraph.Adj.symm hv3u1))
          rcases hfree b u3 v3 u2 hbu3 hv3u2 with rfl | rfl | rfl | rfl | h | h | h | h
          · exact absurd hv3 (Finset.disjoint_left.mp hdisj23 hb2)
          · exact absurd hbu3 h23
          · exact absurd hv3u2 (fun h => h23 (SimpleGraph.Adj.symm h))
          · exact absurd hu2 (Finset.disjoint_right.mp hdisj23 hu3)
          · exact h
          · exact absurd h (hX2_ind b hb2 u2 hu2)
          · exact absurd h (hX3_ind u3 hu3 v3 hv3)
          · exact absurd (SimpleGraph.Adj.symm h) h23
        · exact SimpleGraph.Adj.symm ((nonadj_same_nbrs G hfree k3 k1 v3 u1 b
            (hX3_props v3 hv3).2.2.2 (hX1_props u1 hu1).2.1 hv3u1
            ⟨ne_of_disjoint_right hdisj13 hv3 hu1, ne_of_disjoint_right hdisj23 hv3 hb2,
             ne_of_disjoint_left hdisj12 hu1 hb2,
             fun h => (hX1_props u1 hu1).1 (h ▸ hk3K), fun h => (hX2_props b hb2).1 (h ▸ hk3K),
             fun h => (hX3_props v3 hv3).1 (h ▸ hk1K), fun h => (hX2_props b hb2).1 (h ▸ hk1K)⟩
            (fun h => (hX1_props u1 hu1).2.2.2 (SimpleGraph.Adj.symm h)) (fun h => (hX2_props b hb2).2.2.2 (SimpleGraph.Adj.symm h))
            (fun h => (hX3_props v3 hv3).2.1 (SimpleGraph.Adj.symm h)) (fun h => (hX2_props b hb2).2.1 (SimpleGraph.Adj.symm h))).mpr (SimpleGraph.Adj.symm hbu1))
      exact p3_sum_contra1 hd7 hA1_gt (by rw [hA1_sum]; ring) hX2_le (hno_univ b (Finset.mem_filter.mp hb2).1 X1 X3 hdisj13 hX1_sub_Y hX3_sub_Y hb_X1 hb_X3)
  -- Hence NO miss chain of length 2 can exist in any direction!
  have hno_miss1 : ∀ u1 ∈ X1, ∀ u2 ∈ X2, ∀ u3 ∈ X3, ¬ G.Adj u1 u2 → G.Adj u1 u3 := by
    intro u1 hu1 u2 hu2 u3 hu3 h12
    by_contra h13
    have h23 : ¬ G.Adj u2 u3 := fun h => h13 ((nonadj_same_nbrs G hfree k1 k2 u1 u2 u3
      (hX1_props u1 hu1).2.1 (hX2_props u2 hu2).2.2.1 h12
      ⟨ne_of_disjoint_left hdisj12 hu1 hu2, ne_of_disjoint_left hdisj13 hu1 hu3,
       ne_of_disjoint_left hdisj23 hu2 hu3,
       fun h => (hX2_props u2 hu2).1 (h ▸ hk1K), fun h => (hX3_props u3 hu3).1 (h ▸ hk1K),
       fun h => (hX1_props u1 hu1).1 (h ▸ hk2K), fun h => (hX3_props u3 hu3).1 (h ▸ hk2K)⟩
      (fun h => (hX2_props u2 hu2).2.1 (SimpleGraph.Adj.symm h)) (fun h => (hX3_props u3 hu3).2.1 (SimpleGraph.Adj.symm h))
      (fun h => (hX1_props u1 hu1).2.2.1 (SimpleGraph.Adj.symm h)) (fun h => (hX3_props u3 hu3).2.2.1 (SimpleGraph.Adj.symm h))).mpr h)
    exact hno_indep_triple u1 hu1 u2 hu2 u3 hu3 ⟨h12, h23, h13⟩
  have hno_miss2 : ∀ u1 ∈ X1, ∀ u2 ∈ X2, ∀ u3 ∈ X3, ¬ G.Adj u1 u2 → G.Adj u2 u3 := by
    intro u1 hu1 u2 hu2 u3 hu3 h12
    have h13 := hno_miss1 u1 hu1 u2 hu2 u3 hu3 h12
    exact (nonadj_same_nbrs G hfree k1 k2 u1 u2 u3
      (hX1_props u1 hu1).2.1 (hX2_props u2 hu2).2.2.1 h12
      ⟨ne_of_disjoint_left hdisj12 hu1 hu2, ne_of_disjoint_left hdisj13 hu1 hu3,
       ne_of_disjoint_left hdisj23 hu2 hu3,
       fun h => (hX2_props u2 hu2).1 (h ▸ hk1K), fun h => (hX3_props u3 hu3).1 (h ▸ hk1K),
       fun h => (hX1_props u1 hu1).1 (h ▸ hk2K), fun h => (hX3_props u3 hu3).1 (h ▸ hk2K)⟩
      (fun h => (hX2_props u2 hu2).2.1 (SimpleGraph.Adj.symm h)) (fun h => (hX3_props u3 hu3).2.1 (SimpleGraph.Adj.symm h))
      (fun h => (hX1_props u1 hu1).2.2.1 (SimpleGraph.Adj.symm h)) (fun h => (hX3_props u3 hu3).2.2.1 (SimpleGraph.Adj.symm h))).mp h13
  have hno_miss3 : ∀ u1 ∈ X1, ∀ u2 ∈ X2, ∀ u3 ∈ X3, ¬ G.Adj u2 u3 → G.Adj u1 u2 := by
    intro u1 hu1 u2 hu2 u3 hu3 h23
    by_contra h12
    exact h23 (hno_miss2 u1 hu1 u2 hu2 u3 hu3 h12)
  have hno_miss4 : ∀ u1 ∈ X1, ∀ u2 ∈ X2, ∀ u3 ∈ X3, ¬ G.Adj u1 u3 → G.Adj u1 u2 := by
    intro u1 hu1 u2 hu2 u3 hu3 h13
    by_contra h12
    exact h13 (hno_miss1 u1 hu1 u2 hu2 u3 hu3 h12)
  have hno_miss5 : ∀ u1 ∈ X1, ∀ u2 ∈ X2, ∀ u3 ∈ X3, ¬ G.Adj u1 u3 → G.Adj u2 u3 := by
    intro u1 hu1 u2 hu2 u3 hu3 h13
    by_contra h23
    have h12 : ¬ G.Adj u1 u2 := fun h => by
      have : G.Adj u1 u2 ↔ G.Adj u3 u2 := nonadj_same_nbrs G hfree k1 k3 u1 u3 u2
        (hX1_props u1 hu1).2.1 (hX3_props u3 hu3).2.2.2 h13
        ⟨ne_of_disjoint_left hdisj13 hu1 hu3, ne_of_disjoint_left hdisj12 hu1 hu2,
         ne_of_disjoint_right hdisj23 hu3 hu2,
         fun h => (hX3_props u3 hu3).1 (h ▸ hk1K), fun h => (hX2_props u2 hu2).1 (h ▸ hk1K),
         fun h => (hX1_props u1 hu1).1 (h ▸ hk3K), fun h => (hX2_props u2 hu2).1 (h ▸ hk3K)⟩
        (fun h => (hX3_props u3 hu3).2.1 (SimpleGraph.Adj.symm h)) (fun h => (hX2_props u2 hu2).2.1 (SimpleGraph.Adj.symm h))
        (fun h => (hX1_props u1 hu1).2.2.2 (SimpleGraph.Adj.symm h)) (fun h => (hX2_props u2 hu2).2.2.2 (SimpleGraph.Adj.symm h))
      exact h23 (SimpleGraph.Adj.symm (this.mp h))
    exact hno_indep_triple u1 hu1 u2 hu2 u3 hu3 ⟨h12, h23, h13⟩
  have hno_miss6 : ∀ u1 ∈ X1, ∀ u2 ∈ X2, ∀ u3 ∈ X3, ¬ G.Adj u2 u3 → G.Adj u1 u3 := by
    intro u1 hu1 u2 hu2 u3 hu3 h23
    by_contra h13
    exact h23 (hno_miss5 u1 hu1 u2 hu2 u3 hu3 h13)
  -- Define the 6 miss sets Mij
  set M12 := X1.filter (fun u => ∃ v ∈ X2, ¬ G.Adj u v)
  set M13 := X1.filter (fun u => ∃ v ∈ X3, ¬ G.Adj u v)
  set M21 := X2.filter (fun u => ∃ v ∈ X1, ¬ G.Adj u v)
  set M23 := X2.filter (fun u => ∃ v ∈ X3, ¬ G.Adj u v)
  set M31 := X3.filter (fun u => ∃ v ∈ X1, ¬ G.Adj u v)
  set M32 := X3.filter (fun u => ∃ v ∈ X2, ¬ G.Adj u v)
  -- Every vertex in Xi belongs to one of its two miss sets (since |Xj| + |Xl| ≥ d + 3 > d - 1)
  have hX1_cov : M12 ∪ M13 = X1 := by
    ext u; simp only [Finset.mem_union, M12, M13, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
    · intro hu
      by_contra hnone
      push Not at hnone
      exact p3_sum_contra1 hd7 hA1_gt hA1_sum hX1_le (hno_univ u (Finset.mem_filter.mp hu).1 X2 X3 hdisj23 hX2_sub_Y hX3_sub_Y (fun v hv => hnone.1 hu v hv) (fun v hv => hnone.2 hu v hv))
  have hX2_cov : M21 ∪ M23 = X2 := by
    ext u; simp only [Finset.mem_union, M21, M23, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
    · intro hu
      by_contra hnone
      push Not at hnone
      exact p3_sum_contra1 hd7 hA1_gt (by rw [hA1_sum]; ring) hX2_le (hno_univ u (Finset.mem_filter.mp hu).1 X1 X3 hdisj13 hX1_sub_Y hX3_sub_Y (fun v hv => hnone.1 hu v hv) (fun v hv => hnone.2 hu v hv))
  have hX3_cov : M31 ∪ M32 = X3 := by
    ext u; simp only [Finset.mem_union, M31, M32, Finset.mem_filter]
    constructor
    · rintro (⟨h, _⟩ | ⟨h, _⟩); exact h; exact h
    · intro hu
      by_contra hnone
      push Not at hnone
      exact p3_sum_contra1 hd7 hA1_gt (by rw [hA1_sum]; ring) hX3_le (hno_univ u (Finset.mem_filter.mp hu).1 X1 X2 hdisj12 hX1_sub_Y hX2_sub_Y (fun v hv => hnone.1 hu v hv) (fun v hv => hnone.2 hu v hv))
  -- If M12 and M13 are both nonempty => contradiction!
  have hX1_pure : ¬ (M12.Nonempty ∧ M13.Nonempty) := by
    rintro ⟨⟨a1, ha1⟩, ⟨b1, hb1⟩⟩
    obtain ⟨a2, ha2, ha12⟩ := (Finset.mem_filter.mp ha1).2
    obtain ⟨b3, hb3, hb13⟩ := (Finset.mem_filter.mp hb1).2
    have hdeg_a2 : X3.card + M13.card ≤ d - 1 :=
      hno_univ a2 (Finset.mem_filter.mp ha2).1 X3 M13
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj13.symm)
        hX3_sub_Y ((Finset.filter_subset _ _).trans hX1_sub_Y)
        (fun v3 hv3 => hno_miss2 a1 (Finset.mem_filter.mp ha1).1 a2 ha2 v3 hv3 ha12)
        (fun x hx => by
          obtain ⟨y3, hy3, hxy3⟩ := (Finset.mem_filter.mp hx).2
          exact SimpleGraph.Adj.symm (hno_miss4 x (Finset.mem_filter.mp hx).1 a2 ha2 y3 hy3 hxy3))
    have hdeg_b3 : X2.card + M12.card ≤ d - 1 :=
      hno_univ b3 (Finset.mem_filter.mp hb3).1 X2 M12
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj12.symm)
        hX2_sub_Y ((Finset.filter_subset _ _).trans hX1_sub_Y)
        (fun v2 hv2 => SimpleGraph.Adj.symm (hno_miss5 b1 (Finset.mem_filter.mp hb1).1 v2 hv2 b3 hb3 hb13))
        (fun x hx => by
          obtain ⟨y2, hy2, hxy2⟩ := (Finset.mem_filter.mp hx).2
          exact SimpleGraph.Adj.symm (hno_miss1 x (Finset.mem_filter.mp hx).1 y2 hy2 b3 hb3 hxy2))
    have hX1_le_sum : X1.card ≤ M12.card + M13.card := by
      rw [← hX1_cov]; exact Finset.card_union_le M12 M13
    exact p3_pure_contra hd7 hA1_gt hA1_sum hdeg_a2 hdeg_b3 hX1_le_sum
  have hX2_pure : ¬ (M21.Nonempty ∧ M23.Nonempty) := by
    rintro ⟨⟨a2, ha2⟩, ⟨b2, hb2⟩⟩
    obtain ⟨a1, ha1, ha21⟩ := (Finset.mem_filter.mp ha2).2
    obtain ⟨b3, hb3, hb23⟩ := (Finset.mem_filter.mp hb2).2
    have hdeg_a1 : X3.card + M23.card ≤ d - 1 :=
      hno_univ a1 (Finset.mem_filter.mp ha1).1 X3 M23
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj23.symm)
        hX3_sub_Y ((Finset.filter_subset _ _).trans hX2_sub_Y)
        (fun v3 hv3 => hno_miss1 a1 ha1 a2 (Finset.mem_filter.mp ha2).1 v3 hv3 (fun h => ha21 (SimpleGraph.Adj.symm h)))
        (fun x hx => by
          obtain ⟨y3, hy3, hxy3⟩ := (Finset.mem_filter.mp hx).2
          exact hno_miss3 a1 ha1 x (Finset.mem_filter.mp hx).1 y3 hy3 hxy3)
    have hdeg_b3 : X1.card + M21.card ≤ d - 1 :=
      hno_univ b3 (Finset.mem_filter.mp hb3).1 X1 M21
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj12)
        hX1_sub_Y ((Finset.filter_subset _ _).trans hX2_sub_Y)
        (fun v1 hv1 => SimpleGraph.Adj.symm (hno_miss6 v1 hv1 b2 (Finset.mem_filter.mp hb2).1 b3 hb3 hb23))
        (fun x hx => by
          obtain ⟨y1, hy1, hxy1⟩ := (Finset.mem_filter.mp hx).2
          exact SimpleGraph.Adj.symm (hno_miss2 y1 hy1 x (Finset.mem_filter.mp hx).1 b3 hb3 (fun h => hxy1 (SimpleGraph.Adj.symm h))))
    have hX2_le_sum : X2.card ≤ M21.card + M23.card := by
      rw [← hX2_cov]; exact Finset.card_union_le M21 M23
    exact p3_pure_contra hd7 hA1_gt (by rw [hA1_sum]; ring) hdeg_a1 hdeg_b3 hX2_le_sum
  have hX3_pure : ¬ (M31.Nonempty ∧ M32.Nonempty) := by
    rintro ⟨⟨a3, ha3⟩, ⟨b3, hb3⟩⟩
    obtain ⟨a1, ha1, ha31⟩ := (Finset.mem_filter.mp ha3).2
    obtain ⟨b2, hb2, hb32⟩ := (Finset.mem_filter.mp hb3).2
    have hdeg_a1 : X2.card + M32.card ≤ d - 1 :=
      hno_univ a1 (Finset.mem_filter.mp ha1).1 X2 M32
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj23)
        hX2_sub_Y ((Finset.filter_subset _ _).trans hX3_sub_Y)
        (fun v2 hv2 => hno_miss4 a1 ha1 v2 hv2 a3 (Finset.mem_filter.mp ha3).1 (fun h => ha31 (SimpleGraph.Adj.symm h)))
        (fun x hx => by
          obtain ⟨y2, hy2, hxy2⟩ := (Finset.mem_filter.mp hx).2
          exact hno_miss6 a1 ha1 y2 hy2 x (Finset.mem_filter.mp hx).1 (fun h => hxy2 (SimpleGraph.Adj.symm h)))
    have hdeg_b2 : X1.card + M31.card ≤ d - 1 :=
      hno_univ b2 (Finset.mem_filter.mp hb2).1 X1 M31
        (Finset.disjoint_of_subset_right (Finset.filter_subset _ _) hdisj13)
        hX1_sub_Y ((Finset.filter_subset _ _).trans hX3_sub_Y)
        (fun v1 hv1 => SimpleGraph.Adj.symm (hno_miss3 v1 hv1 b2 hb2 b3 (Finset.mem_filter.mp hb3).1 (fun h => hb32 (SimpleGraph.Adj.symm h))))
        (fun x hx => by
          obtain ⟨y1, hy1, hxy1⟩ := (Finset.mem_filter.mp hx).2
          exact hno_miss5 y1 hy1 b2 hb2 x (Finset.mem_filter.mp hx).1 (fun h => hxy1 (SimpleGraph.Adj.symm h)))
    have hX3_le_sum : X3.card ≤ M31.card + M32.card := by
      rw [← hX3_cov]; exact Finset.card_union_le M31 M32
    exact p3_pure_contra hd7 hA1_gt (by rw [hA1_sum]; ring) hdeg_a1 hdeg_b2 hX3_le_sum
  -- All 3 parts X1, X2, X3 are nonempty, so each has at least one nonempty miss set — contradiction!
  have hX1_ne : X1.Nonempty := Finset.card_pos.mp (p3_pos_of_bound hd7 hA1_gt hA1_sum hX2_le hX3_le)
  have hX2_ne : X2.Nonempty := Finset.card_pos.mp (p3_pos_of_bound hd7 hA1_gt (by rw [hA1_sum]; ring) hX1_le hX3_le)
  have hX3_ne : X3.Nonempty := Finset.card_pos.mp (p3_pos_of_bound hd7 hA1_gt (by rw [hA1_sum]; ring) hX1_le hX2_le)
  have h1_or : M12.Nonempty ∨ M13.Nonempty := by
    rw [← Finset.union_nonempty, hX1_cov]; exact hX1_ne
  have h3_or : M31.Nonempty ∨ M32.Nonempty := by
    rw [← Finset.union_nonempty, hX3_cov]; exact hX3_ne
  have h12_21 : M12.Nonempty → M21.Nonempty := fun ⟨u, hu⟩ => by
    obtain ⟨v, hv, huv⟩ := (Finset.mem_filter.mp hu).2
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, u, (Finset.mem_filter.mp hu).1, fun h => huv (SimpleGraph.Adj.symm h)⟩⟩
  have h13_31 : M13.Nonempty → M31.Nonempty := fun ⟨u, hu⟩ => by
    obtain ⟨v, hv, huv⟩ := (Finset.mem_filter.mp hu).2
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, u, (Finset.mem_filter.mp hu).1, fun h => huv (SimpleGraph.Adj.symm h)⟩⟩
  have h31_13 : M31.Nonempty → M13.Nonempty := fun ⟨u, hu⟩ => by
    obtain ⟨v, hv, huv⟩ := (Finset.mem_filter.mp hu).2
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, u, (Finset.mem_filter.mp hu).1, fun h => huv (SimpleGraph.Adj.symm h)⟩⟩
  have h32_23 : M32.Nonempty → M23.Nonempty := fun ⟨u, hu⟩ => by
    obtain ⟨v, hv, huv⟩ := (Finset.mem_filter.mp hu).2
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, u, (Finset.mem_filter.mp hu).1, fun h => huv (SimpleGraph.Adj.symm h)⟩⟩
  have h21_12 : M21.Nonempty → M12.Nonempty := fun ⟨u, hu⟩ => by
    obtain ⟨v, hv, huv⟩ := (Finset.mem_filter.mp hu).2
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, u, (Finset.mem_filter.mp hu).1, fun h => huv (SimpleGraph.Adj.symm h)⟩⟩
  have h23_32 : M23.Nonempty → M32.Nonempty := fun ⟨u, hu⟩ => by
    obtain ⟨v, hv, huv⟩ := (Finset.mem_filter.mp hu).2
    exact ⟨v, Finset.mem_filter.mpr ⟨hv, u, (Finset.mem_filter.mp hu).1, fun h => huv (SimpleGraph.Adj.symm h)⟩⟩
  rcases h1_or with h12 | h13
  · rcases h3_or with h31 | h32
    · exact hX1_pure ⟨h12, h31_13 h31⟩
    · exact hX2_pure ⟨h12_21 h12, h32_23 h32⟩
  · have h2_or : M21.Nonempty ∨ M23.Nonempty := by
      rw [← Finset.union_nonempty, hX2_cov]; exact hX2_ne
    rcases h2_or with h21 | h23
    · exact hX1_pure ⟨h21_12 h21, h13⟩
    · exact hX3_pure ⟨h13_31 h13, h23_32 h23⟩

/-! ### Part 10: Main upper bound and theorem -/

private lemma card_edges_le_of_no_isolated {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hfree : Is2K2Free G) (hdeg : ∀ v, G.degree v ≤ d)
    (hno_iso : ∀ v : V, 0 < G.degree v) :
    4 * G.edgeFinset.card ≤ 5 * d ^ 2 := by
  by_cases hbip : ∃ A : Finset V,
      (∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) ∧
      (∀ x ∈ Finset.univ \ A, ∀ y ∈ Finset.univ \ A, ¬ G.Adj x y)
  · obtain ⟨A, hA, hB⟩ := hbip
    have h1 := card_edges_le_of_bipartite G hfree hdeg A hA hB
    omega
  · by_cases htri : ∃ x y z : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj x z
    · obtain ⟨K, hKcl, hK3, hKmax, hdom⟩ := exists_dominating_max_clique G hfree hno_iso htri
      by_cases hp3 : K.card = 3
      · exact case_p_eq_3 G hfree hdeg K hKcl hp3 hKmax hdom
      · by_cases hp4 : K.card = 4
        · exact case_p_eq_4 G hfree hdeg K hKcl hp4 hKmax hdom
        · exact case_p_ge_5 G hfree hdeg K hKcl (by omega) hdom
    · push Not at htri
      exact card_edges_le_of_triangle_free_nonbipartite G hfree hdeg hno_iso htri hbip

private lemma card_edges_le_five_quarters {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hfree : Is2K2Free G) (hdeg : ∀ v, G.degree v ≤ d) :
    4 * G.edgeFinset.card ≤ 5 * d ^ 2 := by
  classical
  let S : Finset V := Finset.univ.filter (fun v => 0 < G.degree v)
  let G' : SimpleGraph {v : V // v ∈ S} := G.induce (S : Set V)
  have hfree' : Is2K2Free G' := by
    intro u v w x huv hwx
    rcases hfree u.1 v.1 w.1 x.1 huv hwx with h | h | h | h | h | h | h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Or.inl (Subtype.ext h))
    · exact Or.inr (Or.inr (Or.inl (Subtype.ext h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))
  have hdeg_eq : ∀ u : {v : V // v ∈ S}, G'.degree u = G.degree u.1 := by
    intro u
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun (w : {v : V // v ∈ S}) _ => w.1) ?_ ?_ ?_
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw ⊢
      exact hw
    · intro w1 _ w2 _ h; exact Subtype.ext h
    · intro w hw
      rw [SimpleGraph.mem_neighborFinset] at hw
      have hwS : w ∈ S := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨u.1, (SimpleGraph.mem_neighborFinset G w u.1).mpr (SimpleGraph.Adj.symm hw)⟩
      exact ⟨⟨w, hwS⟩, (SimpleGraph.mem_neighborFinset G' u ⟨w, hwS⟩).mpr hw, rfl⟩
  have hdeg' : ∀ u, G'.degree u ≤ d := fun u => by rw [hdeg_eq]; exact hdeg u.1
  have hno_iso' : ∀ u, 0 < G'.degree u := fun u => by
    rw [hdeg_eq]
    exact (Finset.mem_filter.mp u.2).2
  have hedge_eq : G'.edgeFinset.card = G.edgeFinset.card := by
    have h1 := SimpleGraph.sum_degrees_eq_twice_card_edges G'
    have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges G
    have hsum : ∑ u : {v : V // v ∈ S}, G'.degree u = ∑ v : V, G.degree v := by
      have hsub : ∑ u : {v : V // v ∈ S}, G'.degree u = ∑ v ∈ S, G.degree v := by
        simp_rw [hdeg_eq]
        exact Finset.sum_coe_sort S (fun v => G.degree v)
      rw [hsub]
      refine Finset.sum_subset (Finset.subset_univ S) ?_
      intro v _ hvS
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hvS
      exact hvS
    omega
  rw [← hedge_eq]
  exact card_edges_le_of_no_isolated G' hfree' hdeg' hno_iso'

theorem erdos_934.variants.h_two :
    (∀ d : ℕ, 4 * h 2 d ≤ 5 * d ^ 2 + 4) ∧
      ∀ d : ℕ, Even d → 4 * h 2 d = 5 * d ^ 2 + 4 := by
  have hupper : ∀ d : ℕ, h 2 d ≤ 5 * d ^ 2 / 4 + 1 := by
    intro d
    apply h_le
    intro n G hdeg hcard
    classical
    by_contra hnot
    have hfree : Is2K2Free G := (is2K2Free_iff_not_hasFarEdges G).mpr hnot
    have hdeg' : ∀ v : Fin n, G.degree v ≤ d := fun v => by
      have hv := hdeg v
      simp only [← G.coe_neighborFinset, Set.ncard_coe_finset,
        SimpleGraph.card_neighborFinset_eq_degree] at hv
      exact hv
    have hcard' : 5 * d ^ 2 / 4 + 1 ≤ G.edgeFinset.card := by
      simp only [← G.coe_edgeFinset, Set.ncard_coe_finset] at hcard
      exact hcard
    have hbound := card_edges_le_five_quarters G hfree hdeg'
    omega
  refine ⟨fun d => ?_, fun d hd => ?_⟩
  · have := hupper d
    omega
  · obtain ⟨k, rfl⟩ := hd
    have hup : 4 * h 2 (k + k) ≤ 5 * (k + k) ^ 2 + 4 := by
      have := hupper (k + k); omega
    have hlow : 5 * k ^ 2 + 1 ≤ h 2 (k + k) := by
      unfold h
      refine le_csInf ?_ ?_
      · refine ⟨5 * (k + k) ^ 2 / 4 + 1, ?_⟩
        intro n G hdeg hcard
        classical
        by_contra hnot
        have hfree : Is2K2Free G := (is2K2Free_iff_not_hasFarEdges G).mpr hnot
        have hdeg' : ∀ v : Fin n, G.degree v ≤ k + k := fun v => by
          have hv := hdeg v
          simp only [← G.coe_neighborFinset, Set.ncard_coe_finset,
            SimpleGraph.card_neighborFinset_eq_degree] at hv
          exact hv
        have hcard' : 5 * (k + k) ^ 2 / 4 + 1 ≤ G.edgeFinset.card := by
          simp only [← G.coe_edgeFinset, Set.ncard_coe_finset] at hcard
          exact hcard
        have hbound := card_edges_le_five_quarters G hfree hdeg'
        omega
      · intro m hm
        by_contra hlt
        push Not at hlt
        have hfar := hm (5 * k) (c5Blowup k) (fun v => by
          simp only [← (c5Blowup k).coe_neighborFinset, Set.ncard_coe_finset,
            SimpleGraph.card_neighborFinset_eq_degree, c5Blowup_degree]
          omega) (by
          simp only [← (c5Blowup k).coe_edgeFinset, Set.ncard_coe_finset, c5Blowup_edge_card]
          omega)
        exact ((is2K2Free_iff_not_hasFarEdges (c5Blowup k)).mp (c5Blowup_is2K2Free k)) hfar
    have hring : 5 * (k + k) ^ 2 + 4 = 4 * (5 * k ^ 2 + 1) := by ring
    omega


end Erdos934
