/-
Cancellation of the multipliers on the real axis by the imaginary period.
-/
import FirstFoot.SamplePeriod
import FirstFoot.SampleVertical

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

variable {P F W : ℂ → ℂ} {n : ℕ} {T : ℝ} {a b s : ℂ}

def Bracket (P F W : ℂ → ℂ) (s : ℂ) : Prop :=
  ∀ z, s * P z ^ 2 - P z * deriv F z + deriv P z * F z = W z

theorem ratio_deriv (hp : Differentiable ℂ P) (hf : Differentiable ℂ F)
    (h : Bracket P F W s) (z : ℂ) (hn : P z ≠ 0) :
    HasDerivAt (F / P) (s - W z / P z ^ 2) z := by
  refine ((hf z).hasDerivAt.div (hp z).hasDerivAt hn).congr_deriv ?_
  rw [← h z]
  field_simp
  ring

theorem multiplier_ratio (hp : Multiplier P n T a) (hw : Multiplier W (2*n) T b)
    (ha : a ≠ 0) (z : ℂ) (hn : P z ≠ 0) :
    W (z+((2*T:ℝ):ℂ)) / P (z+((2*T:ℝ):ℂ)) ^ 2 =
      b / a^2 * (W z / P z ^ 2) := by
  rw [hp,hw,show ((↑(2*n):ℂ)*z) = n*z+n*z by push_cast; ring,Complex.exp_add]
  have he := Complex.exp_ne_zero ((n:ℂ)*z)
  field_simp

theorem affine_shift (hp : Differentiable ℂ P) (hf : Differentiable ℂ F)
    (h0 : ∀ x : ℝ, P x ≠ 0) (h : Bracket P F W s)
    (hu : Multiplier P n T a) (hv : Multiplier W (2*n) T b) (ha : a ≠ 0) :
    ∃ d : ℂ, ∀ z : ℂ, F (z+((2*T:ℝ):ℂ)) = a * Complex.exp (n*z) *
      (b/a^2 * F z + ((s-(b/a^2)*s)*z + d)*P z) := by
  let r := b/a^2
  let L := F / P
  let D (z : ℂ) := L (z+((2*T:ℝ):ℂ)) - r * L z - (s-r*s)*z
  have hh (x : ℝ) : HasDerivAt D 0 (x:ℂ) := by
    have hn : P ((x:ℂ)+((2*T:ℝ):ℂ)) ≠ 0 := by rw [← Complex.ofReal_add]; exact h0 _
    have hd := (((ratio_deriv hp hf h _ hn).comp_add_const (x:ℂ) ((2*T:ℝ):ℂ)).sub
      ((ratio_deriv hp hf h _ (h0 x)).const_mul r)).sub
      ((hasDerivAt_id' (x:ℂ)).const_mul (s-r*s))
    refine hd.congr_deriv ?_
    rw [multiplier_ratio hu hv ha _ (h0 x)]
    unfold r
    ring
  let d := D 0
  have hc (x : ℝ) : D x = d := by
    simpa only [d,Complex.ofReal_zero] using
      is_const_of_deriv_eq_zero (fun y => (hh y).comp_ofReal.differentiableAt)
        (fun y => (hh y).comp_ofReal.deriv) x 0
  let G (z : ℂ) := a * Complex.exp (n*z) * (r*F z+((s-r*s)*z+d)*P z)
  have he : (fun z => F (z+((2*T:ℝ):ℂ))) = G := by
    refine real_identity (by fun_prop) (by unfold G; fun_prop) fun x => ?_
    have hn : P ((x:ℂ)+((2*T:ℝ):ℂ)) ≠ 0 := by rw [← Complex.ofReal_add]; exact h0 _
    have hh' := hc x
    simp only [D,L,Pi.div_apply] at hh'
    have hq : F ((x:ℂ)+((2*T:ℝ):ℂ)) / P ((x:ℂ)+((2*T:ℝ):ℂ)) =
        r * (F x / P x) + ((s-r*s)*x+d) := by linear_combination hh'
    rw [(div_eq_iff hn).mp hq,hu]
    unfold G
    have := h0 x
    field_simp
  exact ⟨d,fun z => congrFun he z⟩

end Sampling

end
end HeatKernel.FirstFoot
