/-
Write the second-order Gaussian correction using the ordinary trace and the Riesz representative of the Hessian.
-/
import PolarHeat.ThroughTrace

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Geometry Riemann Module MeasureTheory
open scoped ContDiff
variable {a v : V} {s u : ℝ} {f : V → ℝ} {F H : ℝ × V → ℝ}

variable [FiniteDimensional ℝ V] {g : V → ℝ} {G : ℝ → V → ℝ}

open Metric
variable [MeasurableSpace V] [BorelSpace V]

variable {b : ContDiffBump (0:V)} {ℓ : V →L[ℝ] ℝ}

def raised (B : Form V) : V →ₗ[ℝ] V where
  toFun x := (InnerProductSpace.toDual ℝ V).symm (B x)
  map_add' := by simp
  map_smul' := by simp

omit [MeasurableSpace V] [BorelSpace V] in
lemma raised_inner (B : Form V) (x y : V) :
    ⟪raised B x,y⟫ = B x y := InnerProductSpace.toDual_symm_apply

lemma covariance_self (R : ι → Factor V) (q v w : V) :
    ⟪covariance R q v,w⟫ = ⟪v,covariance R q w⟫ := by
  rw [real_inner_comm (covariance R q w),covariance_inner,covariance_inner,covarianceRow_symm]

theorem covariance_trace (h : StarFlow R G) (q : V) (B : Form V) :
    moment2 R q B = 2 * μ0 R q * LinearMap.trace ℝ V ((covariance R q).comp (raised B)) := by
  let e := stdOrthonormalBasis ℝ V
  rw [covariance_sum h q B e,LinearMap.trace_eq_matrix_trace ℝ e.toBasis,Matrix.trace]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply,LinearMap.toMatrix_apply,e.coe_toBasis_repr_apply,e.repr_apply_apply,
    LinearMap.comp_apply,real_inner_comm,covariance_self,raised_inner]
  rfl

end
end PolarHeat.Stratum
