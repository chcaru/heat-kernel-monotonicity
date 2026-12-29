/-
Every excluded full lattice has a single rising radius eventually, by induction on dimension.
-/
import PolarHeat.PeriodDecision
import PolarHeat.FlatInclusion

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open Deck FlatLaw

variable {L S T : Submodule ℤ V} {W : Submodule ℝ V}


open ADE

lemma closed_split {A U : Set V} (h : ClosedPart A U) :
    Split (Submodule.span ℤ A) (Submodule.span ℤ U)
      (orthPeriods (Submodule.span ℤ A) (Submodule.span ℤ U)) := by
  apply (split_iff (Submodule.span_mono h.1)).mpr
  apply Submodule.span_le.mpr
  intro x hx
  by_cases hu : x ∈ U
  · exact Submodule.mem_sup_left (Submodule.subset_span hu)
  apply Submodule.mem_sup_right
  exact ⟨Submodule.subset_span hx,fun y hy =>
    span_ortho (fun v hv => (real_inner_comm ..).trans (h.2 x hx hu v hv)) hy⟩

lemma shape_member {U : Set V} {r : ℝ} (h : Shape r U) : U.Nonempty := by
  cases h with
  | path c => exact ⟨_,Chain.node c.length⟩
  | fork | exceptional => exact Set.insert_nonempty ..

variable [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]

lemma part (hn : L ≠ ⊥) (h : ¬RayRise L) :
    Block L ∨ ∃ S T, Split L S T ∧ S ≠ ⊥ ∧ T ≠ ⊥ := by
  obtain ⟨r,m⟩ := exists_minimum hn
  have ht := triangle h
  obtain ⟨A,q,b,h₁,h₂,he⟩ := base_exists m ht
  obtain ⟨U,hU,c⟩ := b.component h₁ h₂
  have hs := closed_split hU
  rw [he] at hs
  have g := (m.split ht).trans hs
  by_cases hu : L = Submodule.span ℤ U
  · exact Or.inl (c.block m.pos hu h)
  refine Or.inr ⟨_,_,g,?_,fun ht => hu (by rw [g.eq,ht,sup_bot_eq])⟩
  obtain ⟨x,hx⟩ := shape_member c
  have hx' : x ∈ Submodule.span ℤ U := Submodule.subset_span hx
  exact fun h₀ => m.ne (b.roots (hU.1 hx)) (by simpa [h₀] using hx')

theorem no_ray_list (h : ¬RayRise L) : FlatList L := by
  generalize hd : Module.finrank ℝ V = d
  induction d using Nat.strong_induction_on generalizing V with
  | h d ih =>
    by_cases hn : L = ⊥
    · rw [hn];exact .empty
    rcases part hn h with hb|⟨S,T,e,hs,ht⟩
    · exact .cons (Split.trivial L) hb .empty
    have hf {A B : Submodule ℤ V} (g : Split L A B) (hn : B ≠ ⊥) : FlatList A := by
      haveI : DiscreteTopology A := discrete_subperiod g.le
      haveI := hull_full A
      have he := g.symm.smaller hn
      rw [IsZLattice.span_top (L := L) (K := ℝ),finrank_top,hd] at he
      exact from_hull (ih _ he (mt g.lift_rise h) rfl)
    exact e.join_list (hf e ht) (hf e.symm hs)

theorem flat_ray_rise (h : ¬FlatList L) : RayRise L :=
  by_contra fun hn => h (no_ray_list hn)
end
end PolarHeat
