/-
Represent the weighted second moment as a bilinear form in arbitrary directions.
-/
import PolarHeat.ThroughCovariance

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

def covarianceRow (R : ι → Factor V) (q v : V) : V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap (𝕜 := ℝ) {
    toFun := fun w => moment2 R q (cross v (innerSL ℝ w)) / (2 * μ0 R q)
    map_add' := by
      intro x y
      have he : cross v (innerSL ℝ (x+y)) = cross v (innerSL ℝ x) + cross v (innerSL ℝ y) := by
        ext u w
        simp [cross]
      rw [he,map_add,add_div]
    map_smul' := by
      intro c x
      have he : cross v (innerSL ℝ (c • x)) = c • cross v (innerSL ℝ x) := by
        ext u w
        simp [cross,mul_left_comm]
      rw [he,map_smul,RingHom.id_apply,smul_eq_mul,smul_eq_mul,mul_div_assoc]
  }

lemma covarianceRow_apply (R : ι → Factor V) (q v w : V) :
    covarianceRow R q v w = moment2 R q (cross v (innerSL ℝ w)) / (2 * μ0 R q) := rfl

lemma covarianceRow_symm (R : ι → Factor V) (q v w : V) :
    covarianceRow R q v w = covarianceRow R q w v := by
  rw [covarianceRow_apply,covarianceRow_apply,moment2_eq,moment2_eq]
  simp only [cross_apply,innerSL_apply_apply]
  simp_rw [mul_comm (⟪v,_⟫ : ℝ) (⟪w,_⟫ : ℝ)]

end
end PolarHeat.Stratum
