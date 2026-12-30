/-
The Gaussian second moment of any bilinear form is its contraction with the covariance.
-/
import PolarHeat.RescaledMoments
import PolarHeat.WallQuadratic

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

attribute [local instance] formNorm formSpace

theorem covariance_pair (h : StarFlow R G) (q v : V) (ℓ : V →L[ℝ] ℝ) :
    moment2 R q (cross v ℓ) = 2 * μ0 R q * ℓ (covariance R q v) := by
  let w := (InnerProductSpace.toDual ℝ V).symm ℓ
  have he : innerSL ℝ w = ℓ := by
    ext x
    exact InnerProductSpace.toDual_symm_apply
  have hn := congrArg (fun f : V →L[ℝ] ℝ => f (covariance R q v)) he
  rw [← hn,innerSL_apply_apply,real_inner_comm,covariance_inner,covarianceRow_apply,he,
    mul_div_cancel₀ _ (mul_pos two_pos (μ0_pos h q)).ne']

theorem covariance_sum (h : StarFlow R G) (q : V) (B : Form V)
    {κ : Type} [Fintype κ] (e : OrthonormalBasis κ ℝ V) :
    moment2 R q B = 2 * μ0 R q * ∑ i, B (e i) (covariance R q (e i)) := by
  have he : B = ∑ i, cross (e i) (B (e i)) := by
    ext x y
    have hv := congrArg (fun u => B u y) (e.sum_repr x)
    simpa [cross,map_sum,_root_.sum_apply,e.repr_apply_apply] using hv.symm
  conv_lhs => rw [he,map_sum]
  rw [mul_sum]
  exact sum_congr rfl fun i _ => covariance_pair h q (e i) _

end
end PolarHeat.Stratum
