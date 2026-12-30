/-
An explicit orthogonal sum of simply laced root lattices, all at the same scale.
-/
import PolarHeat.FlatAlternative

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : Submodule ℤ V}
    {t s r : ℝ} {x y q v w z : V}

namespace ADE
variable {U W : Set V}

/-- A path A, singly forked D or one of the three E diagrams at each step. -/
inductive SumAt (r : ℝ) : Submodule ℤ V → Prop
  | zero : SumAt r ⊥
  | add {L T : Submodule ℤ V} {S : Set V} (c : Shape r S)
      (h : Split L (Submodule.span ℤ S) T) (u : SumAt r T) : SumAt r L

theorem ClosedPart.cut (h : ClosedPart U W) :
    Split (Submodule.span ℤ U) (Submodule.span ℤ W) (Submodule.span ℤ (U \ W)) := by
  constructor
  · rw [← Submodule.span_union,Set.union_sdiff_cancel h.1]
  intro x hx y hy
  rw [real_inner_comm]
  refine span_ortho ?_ hy
  intro u hu
  rw [real_inner_comm]
  exact span_ortho (fun z hz => (real_inner_comm ..).trans (h.2 u hu.1 hu.2 z hz)) hx

theorem Base.sum_at {U : Set V} (h : Base U L r q) (hf : U.Finite) : SumAt r (Submodule.span ℤ U) := by
  by_cases hn : U.Nonempty
  · obtain ⟨W,hw,c⟩ := h.component hn hf
    have b : Base (U \ W) L r q :=
      ⟨h.minimum,fun _ hu => h.roots hu.1,fun _ hu => h.positive _ hu.1,
        fun _ hu _ hv => h.obtuse _ hu.1 _ hv.1⟩
    obtain ⟨x,hx⟩ := shape_member c
    have hd : U \ W ⊂ U :=
      ⟨Set.sdiff_subset,fun h => (h (hw.1 hx)).2 hx⟩
    have hh := Set.ncard_lt_ncard hd hf
    exact .add c hw.cut (b.sum_at hf.sdiff)
  rw [Set.not_nonempty_iff_eq_empty.mp hn,Submodule.span_empty]
  exact .zero
termination_by U.ncard

end ADE
end
end PolarHeat
