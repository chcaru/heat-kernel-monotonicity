/-
Polarization of the centered zonals recovers every centered product of coordinates.
-/
import PolarHeat.RoundTraceSpan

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

def cross (u v : V) := dimR V • (Xc u * Xc v) - ⟪u,v⟫ • (1 : C(S V,ℝ))

omit [FiniteDimensional ℝ V] in
lemma cross_mem (u v : V) : cross u v ∈ twoSpace V := by
  have he : cross u v = (1/2:ℝ) • (Qc (u+v) - Qc u - Qc v) := by
    ext1 y
    simp only [cross,ContinuousMap.sub_apply,ContinuousMap.mul_apply,ContinuousMap.smul_apply,
      Qc_apply,smul_eq_mul,inner_add_left,norm_add_sq_real,Xc_apply,ContinuousMap.one_apply]
    ring
  have h (x : V) : Qc x ∈ twoSpace V := Submodule.subset_span (Set.mem_range_self _)
  rw [he]
  exact (twoSpace V).smul_mem _ ((twoSpace V).sub_mem ((twoSpace V).sub_mem (h _) (h _)) (h _))

lemma expansion (y : V) :
    ∑ i, ⟪stdOrthonormalBasis ℝ V i,y⟫ * ⟪A (stdOrthonormalBasis ℝ V i),y⟫ =
      quadratic A y := by
  let b := stdOrthonormalBasis ℝ V
  have he := congrArg (fun u => ⟪A u,y⟫) (b.sum_repr' y)
  simp only [map_sum,map_smul,sum_inner,real_inner_smul_left] at he
  exact he.trans (real_inner_comm _ _)

theorem expand_restriction (y : S V) :
    (∑ i, cross (stdOrthonormalBasis ℝ V i) (A (stdOrthonormalBasis ℝ V i))) y =
      dimR V * quadratic A y.val - tr A := by
  rw [ContinuousMap.sum_apply]
  simp only [cross,ContinuousMap.sub_apply,ContinuousMap.mul_apply,ContinuousMap.smul_apply,
    smul_eq_mul,ContinuousMap.one_apply,mul_one,Xc_apply]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,expansion,trace_eq]
  rfl

end
end PolarHeat.Round.Harmonics
