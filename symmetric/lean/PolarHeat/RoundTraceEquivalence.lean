/-
Characterization by trace-free symmetric quadratic forms.
-/
import PolarHeat.RoundPolarization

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

variable [Nontrivial V]

theorem trace_iff {f : C(S V,ℝ)} : f ∈ twoSpace V ↔ Represents f := by
  refine ⟨represents,?_⟩
  rintro ⟨A,_,ha,h⟩
  have he : f = (dimR V)⁻¹ • ∑ i, cross (stdOrthonormalBasis ℝ V i)
      (A (stdOrthonormalBasis ℝ V i)) := by
    ext1 y
    rw [ContinuousMap.smul_apply,smul_eq_mul,expand_restriction,ha,sub_zero,h,
      inv_mul_cancel_left₀ (dim_pos V).ne']
  rw [he]
  exact (twoSpace V).smul_mem _ ((twoSpace V).sum_mem (fun _ _ => cross_mem _ _))
end
end PolarHeat.Round.Harmonics
