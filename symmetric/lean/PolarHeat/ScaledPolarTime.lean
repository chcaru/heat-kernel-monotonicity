/-
Transport equation for the scaled solution of the polar heat equation.
-/
import PolarHeat.PulseTrace
import PolarHeat.StarCell

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Geometry Module
open scoped ContDiff

variable [FiniteDimensional ℝ V] {G F : ℝ → V → ℝ} {b : ℕ} {n m : ℝ}
    {f g : V → ℝ}

def exponent (R : ι → Factor V) := ((finrank ℝ V : ℝ) + ∑ i, (R i).m) / 2

lemma polar_pulse (hx : Generic R x) (hf : ContDiffAt ℝ 2 f x) (n t : ℝ) :
    radialOp R (fun y => f y * reversePulse n t y) x =
      reversePulse n t x * (radialOp R f x + fderiv ℝ f x x / t +
        f x * ((exponent R - ampSlope R x x) / t + heatPhase x / t^2)) := by
  have a := (reversePulse_smooth (D := V) n t).differentiable (by simp) x
  let Z (i : ι) := (R i).m * π * cot ((R i).phase x)
  have he (i : ι) :
      Z i * fderiv ℝ (fun y => f y * reversePulse n t y) x (R i).a =
        reversePulse n t x * (Z i * fderiv ℝ f x (R i).a) +
        (reversePulse n t x * f x / t) *
          ((R i).m / 2 - (R i).m / 2 * fSlope ⟪(R i).a,x⟫ * ⟪(R i).a,x⟫) := by
    rw [fixed_mul (hf.differentiableAt (by norm_num)) a,reversePulse_first,
      real_inner_comm (R i).a x,fSlope,mul_assoc _ (_ - _) ⟪(R i).a,x⟫,sub_mul,one_div,
      inv_mul_cancel₀ (hx i).ne]
    dsimp [Z,Factor.phase]
    ring
  change euclidean _ x + ∑ i, Z i * fderiv ℝ (fun y => f y * reversePulse n t y) x (R i).a = _
  simp_rw [he]
  rw [euclidean_pulse hf,sum_add_distrib,← mul_sum,← mul_sum,sum_sub_distrib,← sum_div]
  unfold exponent ampSlope
  change _ = reversePulse n t x * ((euclidean f x + ∑ i, Z i * fderiv ℝ f x (R i).a) +
    fderiv ℝ f x x / t + _)
  ring

theorem scaled_time (hx : Generic R x) (hf : ContDiffAt ℝ 2 (G t) x)
    (h : HasDerivAt (fun u => G u x) (radialOp R (G t) x) t) (ht : 0 < t) :
    HasDerivAt (fun u => scaled (exponent R) G u x)
      (radialOp R (scaled (exponent R) G t) x +
        (ampSlope R x x * scaled (exponent R) G t x -
          fderiv ℝ (scaled (exponent R) G t) x x) / t) t := by
  have he := h.fun_mul (reversePulse_time (exponent R) ht x)
  convert he using 1 <;> try rfl
  unfold scaled
  rw [polar_pulse hx hf,fixed_mul (hf.differentiableAt (by norm_num))
    ((reversePulse_smooth _ _).differentiable (by simp) x),reversePulse_first,
      real_inner_self_eq_norm_sq,heatPhase_eq]
  ring
end
end PolarHeat.Riemann
