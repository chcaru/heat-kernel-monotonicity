/-
Every element of the quadratic projection space comes from a symmetric trace-free operator.
-/
import PolarHeat.RoundTraceOperator

open MeasureTheory Metric Finset Filter Module
open scoped RealInnerProductSpace Topology ContDiff

namespace PolarHeat.Round.Harmonics
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {u v w : V}

open InnerProductSpace
open scoped Laplacian
variable (A : V →L[ℝ] V)

def Represents (f : C(S V,ℝ)) :=
  ∃ A : V →L[ℝ] V, (∀ u v, ⟪A u,v⟫ = ⟪u,A v⟫) ∧ tr A = 0 ∧
    ∀ x : S V, quadratic A x.val = f x

theorem represents {f : C(S V,ℝ)} (hf : f ∈ twoSpace V) : Represents f := by
  induction hf using Submodule.span_induction with
  | mem f hf =>
    obtain ⟨x,rfl⟩ := hf
    exact ⟨_,symmetric x,corrected_trace x,corrected_apply x⟩
  | zero =>
    refine ⟨0,by simp,by simp [tr],fun x => ?_⟩
    simp [quadratic]
  | add f g _ _ u v =>
    obtain ⟨A,a,b,c⟩ := u
    obtain ⟨B,d,e,h⟩ := v
    refine ⟨A+B,fun x y => ?_,?_,fun x => ?_⟩
    · simp only [_root_.add_apply,inner_add_left,inner_add_right,a,d]
    · change LinearMap.trace ℝ V (A.toLinearMap + B.toLinearMap) = 0
      unfold tr at b e
      rw [map_add,b,e,add_zero]
    rw [ContinuousMap.add_apply,← c,← h,quadratic,_root_.add_apply,inner_add_right]
    rfl
  | smul r f _ u =>
    obtain ⟨A,a,b,c⟩ := u
    refine ⟨r • A,fun x y => ?_,?_,fun x => ?_⟩
    · rw [_root_.smul_apply,_root_.smul_apply,real_inner_smul_left,real_inner_smul_right,a]
    · change LinearMap.trace ℝ V (r • A.toLinearMap) = 0
      unfold tr at b
      rw [map_smul,b,smul_zero]
    rw [ContinuousMap.smul_apply,← c,quadratic,_root_.smul_apply,real_inner_smul_right]
    rfl

end
end PolarHeat.Round.Harmonics
