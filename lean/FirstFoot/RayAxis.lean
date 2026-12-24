/-
The signs at the upper boundary are strict on both sides of the selected zero.
-/
import FirstFoot.RayContinuity
import FirstFoot.RayDirection

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open IntegerLaw Laurent Contour

variable {U : ℤ → ℝ} {x : ℝ}

theorem bern_below (hx : x < 0) : (bern (exp_pos x)).Faces π 0 := by
  refine ⟨(1-exp x)/(1+exp x),div_pos (sub_pos.mpr (exp_lt_one_iff.mpr hx))
    (by positivity),?_,?_⟩
  · simp [bern_cos,sub_eq_add_neg]
  simp [bern_sin]

theorem bern_above (hx : 0 < x) : (bern (exp_pos x)).Faces π π := by
  refine ⟨(exp x-1)/(1+exp x),div_pos (sub_pos.mpr (one_lt_exp_iff.mpr hx))
    (by positivity),?_,?_⟩
  · rw [bern_cos,cos_pi]
    ring
  simp [bern_sin]

theorem Beside.factor (a : Beside U x) (i : ℕ) :
    (pair U x i).Faces π (if i = 0 then landing U x else 0) := by
  have hb := (a.strict.monotone (show -(i:ℤ) ≤ 0 by omega)).trans_lt a.left
  have hh := (bern_below (sub_neg.mpr hb)).flip
  rw [neg_zero] at hh
  have hr : (bern (exp_pos (rightArg U x i))).Faces π
      (if i = 0 then landing U x else 0) := by
    by_cases hi : i = 0
    · subst i
      simp only [rightArg,Nat.cast_zero,zero_add,if_true,landing]
      split
      next hy => exact bern_below (sub_neg.mpr hy)
      next hy =>
        exact bern_above (sub_pos.mpr (lt_of_le_of_ne (le_of_not_gt hy) a.regular.symm))
    rw [if_neg hi]
    exact bern_below (sub_neg.mpr (a.right.trans_le
      (a.strict.monotone (show 2 ≤ (i:ℤ)+1 by omega))))
  have he := hr.plus hh
  rw [add_zero] at he
  exact he

theorem Beside.faces (a : Beside U x) (h : Tails U) : (h.law x).Faces π (landing U x) :=
  (h.active x).faces a.factor (hasSum_ite_eq (0:ℕ) (landing U x)).tendsto_sum_nat

theorem zero_angle (p : IntegerLaw) : fourier p.mass 0 = 1 := by
  refine HasSum.tsum_eq ?_
  have he : HasSum (fun i => (p.mass i:ℂ)) (1:ℂ) := by
    simpa only [Complex.ofReal_one] using Complex.hasSum_ofReal.mpr p.probability
  exact he.congr_fun fun i => by simp [tone]

theorem edge_factor (y : ℝ) : factor y π = ((1+exp y:ℝ):ℂ) := by
  apply Complex.ext <;> simp [factor,tone,Complex.exp_re,Complex.exp_im]

end RayCount

end
end HeatKernel.FirstFoot
