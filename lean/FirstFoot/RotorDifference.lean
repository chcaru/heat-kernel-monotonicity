/-
An explicit comparison of the angular increments of one winding and the full heat bank.
-/
import FirstFoot.RotorTotal

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows DualHeat Gaussian Wronskians RayCount Laurent Contour Sampling

variable {m : ℕ} {t a b y : ℝ}

theorem mass_deriv (hm : 0 < m) (ht : 0 < t) (hy : 0 < y) (hu : y < 1) :
    HasDerivAt (fun z => log (massProfile m t z)) (bulk m y t - offset m y) y := by
  have he : HasDerivAt (fun z => total m t z) ((bank m m y 2).tangent.eval t 0) y := by
    have h := Gaussian.tangent m m y 0 ht
    have hd' : HasDerivAt (fun u => (bank m m (y+u) 1).eval t 0)
        ((bank m m y 2).tangent.eval t 0) (y-y) := by rw [sub_self]; exact h
    have hd := hd'.comp (h := fun z => z-y) y ((hasDerivAt_id' y).sub_const y)
    rw [mul_one] at hd
    apply hd.congr_of_eventuallyEq
    filter_upwards with z
    rw [Function.comp_apply,add_sub_cancel]
    rfl
  have hs := (((hasDerivAt_id' y).const_mul π).sin.log (Mixed.sine hy hu).ne').const_mul (m:ℝ)
  refine (((he.log (total_pos hm ht hy hu).ne').fun_sub hs).congr_of_eventuallyEq
     ?_).congr_deriv ?_
  · filter_upwards [lt_mem_nhds hy,gt_mem_nhds hu] with z h₀ h₁
    rw [massProfile,log_div (total_pos hm ht h₀ h₁).ne' (pow_ne_zero _ (Mixed.sine h₀ h₁).ne'),
      log_pow]
  · simp only [mul_one,bulk,offset,total]

def difference (m : ℕ) (j : ℤ) (t y : ℝ) := log (edge m t y j) - log (massProfile m t y)

theorem increment_bound (j : ℤ) (hm : 0 < m) (ht : 0 < t)
    (ha : 0 < a) (hb : b < 1) (hab : a < b) :
    |difference m j t b - difference m j t a| ≤ 3*t*(b-a) := by
  have hd (z : ℝ) (hz : z ∈ Set.Icc a b) :
      HasDerivAt (difference m j t) (adjusted m t z j - bulk m z t) z := by
    have h₀ := ha.trans_le hz.1
    have h₁ := hz.2.trans_lt hb
    exact ((differential hm ht h₀ h₁ j).fun_sub (mass_deriv hm ht h₀ h₁)).congr_deriv
      (sub_sub_sub_cancel_right _ _ _)
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (difference m j t)
    (fun z => adjusted m t z j - bulk m z t) hab
    (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
    (fun z hz => hd z (Set.Ioo_subset_Icc_self hz))
  have h := score_error hm ht (ha.trans hz.1) (hz.2.trans hb) j
  rw [he,abs_div,abs_of_pos (sub_pos.mpr hab),div_le_iff₀ (sub_pos.mpr hab)] at h
  exact h

end SlopeLimit

end
end HeatKernel.FirstFoot
