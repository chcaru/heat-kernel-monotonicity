/-
Strict decrease after cancellation of positive factors in the derivative.
-/
import ClassicalGroups.EdgeVariation

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

variable {H A B C u e w d c p v l : ℝ} {f g : ℝ → ℝ}

namespace Fine
variable (W : Fine m T z C)
include W
theorem rate_estimate (hw : w ∈ Set.Icc (0:ℝ) 1) :
    |rateOfChange m T w+2*curvature z| ≤ 3*(C+10000)*unit m := by
  have hp := W.u_pos
  have hc : 0 < C := by linarith [W.cost]
  have hy := W.third _ (Data.coordinate hw)
  have h1 : |iteratedDeriv 3 (profileLog m T) (w/m)/m/m| ≤ C*unit m := by
    rw [scale,scale (m := m) (iteratedDeriv _ _ _),abs_mul,abs_mul,abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hy hp.le) hp.le).trans
      (mul_le_of_le_one_right (by positivity) (by linarith [W.u_small]))
  have h2 : |2*unit m*gradient m T w*hessian m T w| ≤ 338*unit m := by
    rw [abs_mul,abs_mul,abs_of_pos (by positivity : 0 < 2*unit m)]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left (W.bound_v hw) (by positivity))
      (W.bound_q hw) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have h3 : |w-1| ≤ 1 := by rw [abs_le];constructor <;> linarith [hw.1,hw.2]
  have h4 : |unit m*gradient m T w^2| ≤ 169*unit m := by
    rw [abs_mul,abs_of_pos hp,abs_pow]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (W.bound_v hw) 2)
      hp.le).trans_eq ?_
    ring
  have h5 := mul_le_mul h3 ((abs_add_le _ _).trans (add_le_add h1 h2)) (abs_nonneg _) zero_le_one
  rw [← abs_mul,one_mul] at h5
  rw [rateOfChange,abs_le]
  have h6 := W.qq hw
  rw [abs_le] at h4 h5 h6
  constructor <;> linarith only [h4.1,h4.2,h5.1,h5.2,h6.1,h6.2,hp]

theorem negative_rate (hw : w ∈ Set.Icc (0:ℝ) 1) :
    rateOfChange m T w ≤ -(1/2) := by
  linarith only [(abs_le.mp (W.rate_estimate hw)).2,W.limit,(curv_bounds W.toScale).1]

theorem decreasing : StrictAntiOn (variation m T) (Set.Icc (0:ℝ) 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (fun x hx =>
    (W.d_variation hx).continuousAt.continuousWithinAt)
  intro x hx
  rw [(W.d_variation (interior_subset hx)).deriv]
  linarith [W.negative_rate (interior_subset hx)]

theorem exists_zero :
    ∃ w ∈ Set.Ioo (0:ℝ) 1, variation m T w = 0 := by
  have hl : 0 < variation m T 0 := by
    simp only [variation,W.first,zero_pow (by decide : 2 ≠ 0),mul_zero,add_zero,zero_add]
    linarith [(W.strict_q (w := 0) ⟨le_rfl,zero_le_one⟩).2]
  have hu : variation m T 1 < 0 := by
    simp only [variation,sub_self,zero_mul,add_zero]
    linarith [(W.strict_v (w := 1) ⟨zero_le_one,le_rfl⟩).2]
  obtain ⟨w,hw,he⟩ := intermediate_value_Icc' zero_le_one (f := variation m T)
    (fun x hx => (W.d_variation hx).continuousAt.continuousWithinAt)
    (show (0:ℝ) ∈ Set.Icc _ _ from ⟨hu.le,hl.le⟩)
  refine ⟨w,⟨hw.1.lt_of_ne ?_,hw.2.lt_of_ne ?_⟩,he⟩
  · rintro rfl
    exact hl.ne' he
  rintro rfl
  exact hu.ne he

end Fine
end
end HeatKernel.FirstFoot.Layer
