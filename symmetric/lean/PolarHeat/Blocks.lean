/-
The three flat lattices in Gram coordinates. In the trivalent
case the three leaves are orthogonal and the central vector has
inner product +r with each. Negating that vector gives the usual
D₄ simple roots.
-/
import PolarHeat.Completion

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- A scaled copy of ℤ, A₂ or D₄. The generators are periods in
the ambient Euclidean space. The span is taken over the integers. -/
inductive Block : Submodule ℤ V → Prop
  | line (x : V) (hx : x ≠ 0) : Block (Submodule.span ℤ ({x} : Set V))
  | triangular (r : ℝ) (x y : V) (hp : 0 < r)
      (hx : ‖x‖ ^ 2 = 2 * r) (hy : ‖y‖ ^ 2 = 2 * r) (hxy : ⟪x, y⟫ = r) :
      Block (Submodule.span ℤ ({x, y} : Set V))
  | checkerboard (r : ℝ) (x a b c : V) (hp : 0 < r)
      (hx : ‖x‖ ^ 2 = 2 * r) (ha : ‖a‖ ^ 2 = 2 * r)
      (hb : ‖b‖ ^ 2 = 2 * r) (hc : ‖c‖ ^ 2 = 2 * r)
      (hxa : ⟪x, a⟫ = r) (hxb : ⟪x, b⟫ = r) (hxc : ⟪x, c⟫ = r)
      (hab : ⟪a, b⟫ = 0) (hac : ⟪a, c⟫ = 0) (hbc : ⟪b, c⟫ = 0) :
      Block (Submodule.span ℤ ({x, a, b, c} : Set V))

/-- The empty product is included. -/
inductive FlatList : Submodule ℤ V → Prop
  | empty : FlatList ⊥
  | cons {L S T : Submodule ℤ V} (e : Split L S T) (head : Block S) (tail : FlatList T) :
      FlatList L

variable {L : Submodule ℤ V} {r : ℝ} {x y : V} {s E : Finset V}

lemma Balanced.ext_pair [FiniteDimensional ℝ V] [DiscreteTopology L]
    (B : Balanced L) (m : Minimum L r) (h : Clique L r s) (hn : s.card = 2)
    (hE : ∀ z, z ∈ E ↔ Extends L r s z) (he : E.Nonempty) :
    E.card = 3 ∧ (∀ u ∈ E, ∀ v ∈ E, u ≠ v → ⟪u, v⟫ = 0) ∧ ∑ u ∈ E, u = ∑ v ∈ s, v := by
  classical
  have hh : 1 < s.card := by omega
  have forb (u) (hu : u ∈ E) (v) (hv : v ∈ E) (hne : u ≠ v) : ⟪u, v⟫ ≠ r := by
    intro eq
    have eu := (hE u).mp hu
    have ev := (hE v).mp hv
    have e : Extends L r (insert u s) v := by
      refine ⟨ev.1, fun w hw => ?_⟩
      rcases mem_insert.mp hw with rfl | hw
      · exact eq
      exact ev.2 w hw
    have hc := B.no_four m ((h.insert eu).insert e)
    rw [card_insert_of_notMem (Extends.not_mem m e), card_insert_of_notMem (Extends.not_mem m eu)]
      at hc
    omega
  obtain ⟨a, ha⟩ := he
  have hc := (B.complete_card m h hh hE ha (fun z hz hne => forb z hz a ha hne)).2
  refine ⟨hc, fun u hu v hv hne => Extends.orthogonal B m h hh
    ((hE u).mp hu) ((hE v).mp hv) hne (forb u hu v hv hne), ?_⟩
  rw [← B.extensions m h hE, ← center_scale s, hc, hn]
  norm_num

lemma clique_pair [DecidableEq V] (hx : x ∈ Roots L r)
    (hy : y ∈ Roots L r) (he : ⟪x, y⟫ = r) : Clique L r {x, y} := by
  have h : Clique L r {x} :=
    ⟨by simpa, fun u hu v hv huv => (huv ((mem_singleton.mp hu).trans
      (mem_singleton.mp hv).symm)).elim⟩
  rw [Finset.pair_comm]
  exact h.insert ⟨hy, by simpa using he⟩


lemma Balanced.pair_block [FiniteDimensional ℝ V] [DiscreteTopology L] [DecidableEq V]
    (B : Balanced L) (m : Minimum L r) (hx : x ∈ Roots L r)
    (hy : y ∈ Roots L r) (he : ⟪x, y⟫ = r)
    (hE : ∀ z, z ∈ E ↔ Extends L r {x, y} z) :
    Block (Submodule.span ℤ (insert x (insert y (E : Set V)))) := by
  have hne : x ≠ y := by
    intro h
    rw [h, real_inner_self_eq_norm_sq, hy.2] at he
    linarith [m.pos]
  rcases E.eq_empty_or_nonempty with h | h
  · subst E
    simpa using Block.triangular r x y m.pos hx.2 hy.2 he
  have hn : ({x, y} : Finset V).card = 2 := card_eq_two.mpr ⟨x, y, hne, rfl⟩
  obtain ⟨hc, ho, hs⟩ := B.ext_pair m (clique_pair hx hy he) hn hE h
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.mp hc
  have ha : a ∈ ({a, b, c} : Finset V) := by simp
  have hb : b ∈ ({a, b, c} : Finset V) := by simp
  have hc : c ∈ ({a, b, c} : Finset V) := by simp
  have ea := (hE a).mp ha
  have eb := (hE b).mp hb
  have ec := (hE c).mp hc
  have hg := Block.checkerboard r x a b c m.pos hx.2 ea.1.2 eb.1.2 ec.1.2
    (ea.2 x (by simp)) (eb.2 x (by simp)) (ec.2 x (by simp))
    (ho a ha b hb hab) (ho a ha c hc hac) (ho b hb c hc hbc)
  simp only [coe_insert, coe_singleton]
  let P := Submodule.span ℤ ({x, a, b, c} : Set V)
  have hp : y ∈ P := by
    simp [hne, hab, hac, hbc] at hs
    have hP : a + (b + c) - x ∈ P :=
      P.sub_mem (P.add_mem (Submodule.subset_span (by simp : a ∈ ({x, a, b, c} : Set V)))
        (P.add_mem (Submodule.subset_span (by simp)) (Submodule.subset_span (by simp))))
        (Submodule.subset_span (by simp))
    rwa [hs, add_sub_cancel_left] at hP
  have e : Submodule.span ℤ ({x, y, a, b, c} : Set V) = P := by
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
    swap
    · intro z hz
      simp at hz ⊢
      tauto
    intro z hz
    by_cases he' : z = y
    · exact he'.symm ▸ hp
    exact Submodule.subset_span (by simpa [he'] using hz)
  rw [e]
  exact hg
end
end PolarHeat
