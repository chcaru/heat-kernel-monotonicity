/-
Sitewise contributions to the acceleration of L - a S.
The coordinates are relative to X₁ and f(0) = 0 omits self-interaction.
-/
import FirstFoot.Force

open Finset Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

@[simp] theorem force_zero : force 0 = 0 := by simp [force]

@[simp] theorem force_neg (x : ℝ) : force (-x) = -force x := by
  unfold force
  rw [neg_div, Real.cosh_neg, Real.sinh_neg, show (-sinh (x/2))^3 = -(sinh (x/2)^3) by ring, div_neg]

def contribution (L S a z : ℝ) :=
  (1+a)*force z - force (z+L) - a*force (z-S)

variable {L S a z h : ℝ}

theorem contribution_three (L S a : ℝ) :
    contribution L S a (-L) + contribution L S a 0 + contribution L S a S =
      (1+2*a)*force S - (2+a)*force L + (a-1)*force (L+S) := by
  unfold contribution
  rw [show -L-S = -(L+S) by ring, force_neg (L+S), add_comm S L]
  simp
  ring

theorem contribution_left (hl : 0 < L) (hs : 0 < S) (ha : a*S ≤ L) (hh : 0 < h) :
    0 ≤ contribution L S a (-(h+L)) := by
  have hle : h < h+L := by linarith
  have hri : h+L < h+L+S := by linarith
  have hc := force_convex.slope_mono_adjacent hh (hh.trans (hle.trans hri)) hle hri
  rw [add_sub_cancel_left, add_sub_cancel_left, div_le_div_iff₀ hl hs] at hc
  have hf := force_anti (hh.trans hle) (hh.trans (hle.trans hri)) hri.le
  rw [contribution, force_neg, show -(h+L)+L = -h by ring,
    show -(h+L)-S = -(h+L+S) by ring, force_neg, force_neg]
  apply nonneg_of_mul_nonneg_right _ hs
  linarith only [hc, mul_le_mul_of_nonpos_left ha (sub_nonpos.mpr hf)]

theorem contribution_right (hl : 0 < L) (hs : 0 < S) (ha : 1 ≤ a) (hh : 0 < h) :
    -a * force h ≤ contribution L S a (S+h) := by
  have h0 : 0 < S+h := by positivity
  have hf := force_anti h0 (add_pos h0 hl) (le_add_of_nonneg_right hl.le)
  rw [contribution, add_sub_cancel_left]
  linarith only [hf, mul_nonneg (show 0 ≤ a by linarith) (force_pos h0).le]

theorem contribution_inside (hl : 0 < L) (ha : 1 ≤ a) (hz : 0 < z) (hz' : z < S) :
    8 * force S ≤ contribution L S a z := by
  have hs := sub_pos.mpr hz'
  have hd := force_anti hz (add_pos hz hl) (le_add_of_nonneg_right hl.le)
  have he : 8 * force S ≤ force z + force (S-z) := by
    rcases le_total (2*z) S with h | h
    · linarith only [force_scale hz (by norm_num : (1:ℝ) ≤ 2) h, force_pos hs]
    · linarith only [force_scale hs (by norm_num : (1:ℝ) ≤ 2)
        (show 2*(S-z) ≤ S by linarith), force_pos hz]
  rw [contribution, show z-S = -(S-z) by ring, force_neg]
  linarith only [hd, he, mul_le_mul_of_nonneg_right ha (force_pos hz).le,
    mul_le_mul_of_nonneg_right ha (force_pos hs).le]

end
end HeatKernel.FirstFoot
