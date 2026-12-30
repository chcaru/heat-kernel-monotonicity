/-
A self-adjoint covariance operator equal to the identity on the full through-wall kernel.
-/
import PolarHeat.ConeCovector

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

def covariance (R : ι → Factor V) (q : V) : V →ₗ[ℝ] V where
  toFun v := (InnerProductSpace.toDual ℝ V).symm (covarianceRow R q v)
  map_add' := by
    intro x y
    apply ext_inner_right ℝ
    intro v
    rw [inner_add_left]
    simp only [InnerProductSpace.toDual_symm_apply]
    rw [covarianceRow_symm R q (x+y),map_add,covarianceRow_symm R q x,covarianceRow_symm R q y]
  map_smul' := by
    intro c x
    apply ext_inner_right ℝ
    intro v
    rw [RingHom.id_apply,real_inner_smul_left]
    simp only [InnerProductSpace.toDual_symm_apply]
    rw [covarianceRow_symm R q (c • x),map_smul,smul_eq_mul,covarianceRow_symm R q x]

theorem covariance_inner (R : ι → Factor V) (q v w : V) :
    ⟪covariance R q v,w⟫ = covarianceRow R q v w := InnerProductSpace.toDual_symm_apply

theorem covariance_fixed (h : StarFlow R G) (hv : ∀ i ∈ thru R q, ⟪(R i).a,v⟫ = 0) :
    covariance R q v = v := by
  apply ext_inner_right ℝ
  intro w
  rw [covariance_inner,covarianceRow_apply,through_moment hv,innerSL_apply_apply,
    mul_div_cancel_left₀ _ (mul_pos two_pos (μ0_pos h q)).ne',real_inner_comm]

end
end PolarHeat.Stratum
