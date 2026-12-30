/-
Compare the polynomial Taylor remainder to a Gaussian at the worst squared distance.
-/
import PolarHeat.MeshDerivative
import PolarHeat.GaussianPowers

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

open Real Riemann
namespace Stencil

variable {n m : ℕ} {h C B M A δ t : ℝ}

def step (δ t : ℝ) := exp (-δ/(4*t))

lemma tends (hδ : 0 < δ) (n : ℕ) :
    Tendsto (fun t => span n (step δ t)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  simpa [span,step] using (gaussian_power hδ 0).const_mul ((n:ℝ)+1)

lemma absorb (hδ : 0 < δ) (C : ℝ) (m : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),C/t^m * step δ t ≤ 1 := by
  have hl := (gaussian_power hδ (-(m:ℝ))).const_mul C
  rw [mul_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds zero_lt_one),self_mem_nhdsWithin] with t ht hp
  change 0 < t at hp
  rw [rpow_neg hp.le,rpow_natCast] at ht
  unfold step
  rw [div_eq_mul_inv,mul_assoc]
  exact ht.le

theorem remainder (h : M < (n+1:ℕ)*δ) (C : ℝ) (m : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),C/t^m * (span n (step δ t))^(n+1) ≤ exp (-M/(4*t)) := by
  filter_upwards [absorb (sub_pos.mpr h) (C*((n:ℝ)+1)^(n+1)) m] with t ht
  have he := mul_le_mul_of_nonneg_right ht (exp_pos (-M/(4*t))).le
  rw [one_mul] at he
  refine le_trans (le_of_eq ?_) he
  unfold span step
  rw [mul_pow,← exp_nat_mul,mul_assoc _ (exp _) (exp _),← exp_add,
    show -(↑(n+1)*δ-M)/(4*t) + -M/(4*t) = (↑(n+1):ℝ)*(-δ/(4*t)) by ring]
  ring
end Stencil
end
end PolarHeat.Geometry
