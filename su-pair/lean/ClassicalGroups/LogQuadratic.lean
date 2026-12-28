/-
Quadratic approximation in twice differentiable norm, with the first correction.
-/
import ClassicalGroups.LayerFunctions

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

variable {H A B C u e w d c p v l : ℝ} {f g : ℝ → ℝ}

namespace Data
variable (W : Data m T z H C)
include W
theorem Q (hw : w ∈ Set.Icc 0 H) :
    |hessian m T w-approx m z| ≤ C*delta m z/m := by
  have := W.rank
  have e : approx m z = predicted m z/m := by
    unfold approx predicted
    field_simp
  rw [hessian,e,← sub_div,abs_div,Nat.abs_cast]
  exact div_le_div_of_nonneg_right (W.second _ (coordinate hw)) (by positivity)

theorem V (hw : w ∈ Set.Icc 0 H) :
    |gradient m T w-approx m z*w| ≤ C*delta m z/m*w := by
  have h (x : ℝ) (hx : x ∈ Set.Icc 0 w) :
      HasDerivAt (fun y => gradient m T y-approx m z*y) (hessian m T x-approx m z) x := by
    simpa only [mul_one] using! (W.gradient_d (Set.Icc_subset_Icc_right hw.2 hx)).fun_sub
      ((hasDerivAt_id' x).const_mul (approx m z))
  simpa only [W.first,mul_zero,sub_zero] using control_change hw.1 h
    (fun _ hx => W.Q (Set.Icc_subset_Icc_right hw.2 hx))

theorem U (hw : w ∈ Set.Icc 0 H) :
    |height m T w-approx m z*w^2/(2*m)| ≤ C*delta m z/m*w/m*w := by
  have h (x : ℝ) (hx : x ∈ Set.Icc 0 w) :
      HasDerivAt (fun y => height m T y-approx m z*y^2/(2*m))
        ((gradient m T x-approx m z*x)/m) x := by
    have hd := (W.height_d (Set.Icc_subset_Icc_right hw.2 hx)).fun_sub
      (((((hasDerivAt_id' x).fun_pow 2).const_mul (approx m z))).div_const (2*m))
    convert hd using 1 <;> first | rfl | (norm_num;ring)
  have hi : 0 < C := by linarith [W.posC]
  have := delta_positive W.toScale
  have hb (x : ℝ) (hx : x ∈ Set.Icc 0 w) :
      |(gradient m T x-approx m z*x)/m| ≤ C*delta m z/m*w/m := by
    rw [abs_div,Nat.abs_cast]
    exact div_le_div_of_nonneg_right ((W.V (Set.Icc_subset_Icc_right hw.2 hx)).trans
      (mul_le_mul_of_nonneg_left hx.2 (by positivity))) (by positivity)
  simpa [W.zeroth] using control_change hw.1 h hb

theorem normalized (hw : w ∈ Set.Icc 0 H) :
    radial m T (w/m) / K m T (w/m) = (w-1)*gradient m T w/m := by
  rw [W.grad hw,radial]
  ring

theorem ordinate (hw : w ∈ Set.Icc 0 H) :
    radial m T (w/m) / K m T 0 = (w-1)*gradient m T w/m * exp (height m T w) := by
  rw [← W.normalized hw,W.ratio hw,div_mul_div_cancel₀ (W.value hw).ne']

end Data
end
end HeatKernel.FirstFoot.Layer
