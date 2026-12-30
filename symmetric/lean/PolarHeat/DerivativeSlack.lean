/-
The exponential rate survives one derivative using one quarter of the slack for the mesh.
-/
import PolarHeat.MeshExponential

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

open Real Riemann
namespace Stencil

variable {n m : ℕ} {h C B M A δ t : ℝ}

theorem squeeze (hδ : 0 < δ) (hA : 0 ≤ A) (ht : 0 < t) (hd : B ≤ M)
    (ha : 2*A * step δ t ≤ 1) (hr : C ≤ exp (-M/(4*t)))
    (hh : step δ t * h ≤ A * (exp ((2*δ-B)/(4*t)) + C)) :
    h ≤ exp ((4*δ-B)/(4*t)) := by
  have hc : C ≤ exp ((2*δ-B)/(4*t)) :=
    hr.trans (exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith) (by positivity)))
  have h₁ := hh.trans (mul_le_mul_of_nonneg_left (add_le_add_right hc _) hA)
  have hp := exp_pos ((2*δ-B)/(4*t))
  have h₂ := mul_le_mul_of_nonneg_right ha hp.le
  unfold step at h₁ h₂
  apply le_of_mul_le_mul_left _ (exp_pos (-δ/(4*t)))
  apply le_of_mul_le_mul_left _ (exp_pos (-δ/(4*t)))
  have he : exp (-δ/(4*t)) * (exp (-δ/(4*t))*exp ((4*δ-B)/(4*t))) =
      exp ((2*δ-B)/(4*t)) := by rw [← exp_add,← exp_add];congr 1;ring
  rw [he]
  refine (mul_le_mul_of_nonneg_left h₁ (exp_pos _).le).trans ?_
  linarith

theorem slack (hδ : 0 < δ) (hA : 0 ≤ A) (hn : M < (n+1:ℕ)*δ) (C : ℝ) (m : ℕ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ),∀ b ≤ M, ∀ d : ℝ,
      step δ t * d ≤ A * (exp ((2*δ-b)/(4*t)) + C/t^m * (span n (step δ t))^(n+1)) →
      d ≤ exp ((4*δ-b)/(4*t)) := by
  filter_upwards [remainder hn C m,absorb hδ (2*A) 0,self_mem_nhdsWithin] with t hr ha ht b hb d hd
  rw [pow_zero,div_one] at ha
  exact squeeze hδ hA ht hb ha hr hd
end Stencil
end
end PolarHeat.Geometry
