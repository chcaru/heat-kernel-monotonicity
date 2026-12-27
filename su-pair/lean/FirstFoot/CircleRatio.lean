/-
For fixed ordered sites, the ratio of consecutive differences is
strictly increasing and strictly concave as a function of the cosine
parameter. Its logarithmic derivative omits the middle site entirely.
-/
import FirstFoot.CircleParameter
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Circle
noncomputable section

def ratio (T x y z c : ℝ) := (K T c y-K T c z)/(K T c x-K T c y)

variable {T x y z c : ℝ}

structure Triple (T x y z : ℝ) : Prop where
  left : 0 ≤ x
  first : x < y
  second : y < z
  right : z ≤ T

namespace Triple

variable (h : Triple T x y z)
include h

theorem positive : 0 < T := h.left.trans_lt ((h.first.trans h.second).trans_le h.right)

theorem first_gap (hc : Valid c) : 0 < K T c x-K T c y :=
  sub_pos.mpr (hc.strict h.positive ⟨h.left,(h.first.trans h.second).le.trans h.right⟩
    ⟨h.left.trans h.first.le,h.second.le.trans h.right⟩ h.first)

theorem second_gap (hc : Valid c) : 0 < K T c y-K T c z :=
  sub_pos.mpr (hc.strict h.positive ⟨h.left.trans h.first.le,h.second.le.trans h.right⟩
    ⟨h.left.trans (h.first.trans h.second).le,h.right⟩ h.second)

theorem ratio_pos (hc : Valid c) : 0 < ratio T x y z c :=
  div_pos (h.second_gap hc) (h.first_gap hc)

theorem ratio_deriv (hc : Valid c) :
    HasDerivAt (ratio T x y z) (ratio T x y z c * (K T c x-K T c z)) c := by
  have ht := h.positive
  have h1 := (square_sum hc ht x y).mul_right (K T c y-K T c z)
  have h2 := (square_sum hc ht y z).mul_right (K T c x-K T c y)
  have he := h1.unique (h2.congr_fun (fun j => by ring))
  have hp := h.first_gap hc
  have hd := ((hc.parameter ht y).fun_sub (hc.parameter ht z)).div
    ((hc.parameter ht x).fun_sub (hc.parameter ht y)) hp.ne'
  have ha : ((-W T c y - -W T c z) * (K T c x-K T c y) -
      (K T c y-K T c z) * (-W T c x - -W T c y)) / (K T c x-K T c y)^2 =
      ratio T x y z c * (K T c x-K T c z) := by
    unfold ratio
    field_simp
    linarith only [he]
  rw [ha] at hd
  exact hd

theorem log_ratio_deriv (hc : Valid c) :
    HasDerivAt (fun q => Real.log (ratio T x y z q)) (K T c x-K T c z) c := by
  have hd := (h.ratio_deriv hc).log (h.ratio_pos hc).ne'
  rwa [mul_div_cancel_left₀ _ (h.ratio_pos hc).ne'] at hd

theorem ratio_increasing : StrictMonoOn (ratio T x y z) (Ioc (-1) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioc _ _)
  · exact fun c hc => (h.ratio_deriv hc).continuousAt.continuousWithinAt
  intro c hc
  have hv : Valid c := (show c ∈ Ioc (-1) 1 from interior_subset hc)
  rw [(h.ratio_deriv hv).deriv]
  exact mul_pos (h.ratio_pos hv) (by linarith only [h.first_gap hv,h.second_gap hv])

theorem ratio_concave : StrictConcaveOn ℝ (Ioc (-1) 1) (ratio T x y z) := by
  apply strictConcaveOn_of_deriv2_neg (convex_Ioc _ _)
  · exact fun c hc => (h.ratio_deriv hc).continuousAt.continuousWithinAt
  intro c hc
  have hv : Valid c := (show c ∈ Ioc (-1) 1 from interior_subset hc)
  have hd := (h.ratio_deriv hv).mul
    ((hv.parameter h.positive x).fun_sub (hv.parameter h.positive z))
  have he : deriv (ratio T x y z) =ᶠ[𝓝 c] fun q => ratio T x y z q*(K T q x-K T q z) := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hc] with q hq
    exact (h.ratio_deriv hq).deriv
  change deriv (deriv (ratio T x y z)) c < 0
  rw [(hd.congr_of_eventuallyEq he).deriv]
  have hs := hv.square_gap h.positive h.left (h.first.trans h.second) h.right
  linarith only [mul_lt_mul_of_pos_left hs (h.ratio_pos hv)]

end Triple

end
end HeatKernel.FirstFoot.Circle
