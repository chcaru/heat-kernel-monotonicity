/-
The two-term slope at the foot and uniform normalized radial asymptotic.
-/
import ClassicalGroups.LogQuadratic

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

variable {H A B C u e w d c p v l : ℝ} {f g : ℝ → ℝ}
theorem width_estimate (W : Data m T z H C) (hw : w ∈ Set.Icc 0 H) :
    |gradient m T w + curvature z*w| ≤ (C+156)/m*w := by
  have ha := amp_bounds W.toScale
  have hd := delta_positive W.toScale
  have hc : 0 < C := by linarith [W.posC]
  have hi := W.V hw
  rw [approx,abs_le] at hi
  have hm : (0:ℝ) ≤ m := by positivity
  have he := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right hc.le W.uniform) hm) hw.1
  have hy := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha.2 hm) hw.1
  have hl := mul_nonneg (div_nonneg ha.1 hm) hw.1
  rw [abs_le,add_div]
  constructor <;> linarith only [hi.1,hi.2,he,hy,hl]

theorem ratio_estimate (W : Data m T z H C) (hw : w ∈ Set.Icc 0 H) :
    |radial m T (w/m) / K m T (w/m) - w*(1-w)*curvature z/m| ≤
      H^2*(C+156)/m^2 := by
  have hh : 1 ≤ H := W.posH
  have hc : 0 < C := by linarith [W.posC]
  have he : |w-1| ≤ H := by rw [abs_le]; constructor <;> linarith [hw.1,hw.2]
  rw [W.normalized hw,show (w-1)*gradient m T w/m - w*(1-w)*curvature z/m =
    (w-1)*(gradient m T w+curvature z*w)/m by ring,abs_div,Nat.abs_cast,abs_mul]
  refine (div_le_div_of_nonneg_right (mul_le_mul he
    ((width_estimate W hw).trans (mul_le_mul_of_nonneg_left hw.2 (by positivity)))
      (abs_nonneg _) (by linarith)) (by positivity)).trans_eq ?_
  ring

theorem F_slope (W : Data m T z 1 C) :
    |deriv (edgeF m T) (1/m) / ((m+1:ℕ)*edgeF m T (1/m)) - approx m z| ≤
      C*delta m z/m := by
  have hm := W.rank
  have h : ((m+1:ℕ):ℝ)*(1/m)-1 = 1/m := by push_cast;field_simp;ring
  rw [F_deriv hm W.pos,edgeF,h,mul_div_mul_left _ _ (by positivity),
    ← W.grad (w := 1) ⟨zero_le_one,le_rfl⟩]
  simpa using W.V (w := 1) ⟨zero_le_one,le_rfl⟩

theorem foot_amplitude :
    ∃ C > (0:ℝ), ∀ᶠ m : ℕ in atTop, ∀ z : ℝ, 4+eta m ≤ z → z ≤ 12 →
    let T := (m:ℝ)*z/2
    |deriv (edgeF m T) (1/m) / ((m+1:ℕ)*edgeF m T (1/m)) -
      (π^2/3-z+(z+z^2*√(1-4/z))/m)| ≤ C*delta m z/m := by
  obtain ⟨C,hC,h⟩ := bounded (H := 1) le_rfl
  refine ⟨C,by linarith,?_⟩
  filter_upwards [h] with m hm
  intro z hl hr
  simpa only [approx,curvature,neg_sub,amplitude,gap] using F_slope (hm z hl hr)


theorem bounded_radial (hH : 0 ≤ H) :
    ∃ B > (0:ℝ), ∀ᶠ m : ℕ in atTop, ∀ z : ℝ, 4+eta m ≤ z → z ≤ 12 →
      ∀ w ∈ Set.Icc (0:ℝ) H,
      let T := (m:ℝ)*z/2
      0 < K m T (w/m) ∧
      |radial m T (w/m) / K m T (w/m) - w*(1-w)*(z-π^2/3)/m| ≤ B/m^2 := by
  obtain ⟨C,hC,h⟩ := bounded (H := H+1) (by linarith)
  refine ⟨(H+1)^2*(C+156),by positivity,?_⟩
  filter_upwards [h] with m hm
  intro z hl hr w hw
  have W := hm z hl hr
  have hi : w ∈ Set.Icc (0:ℝ) (H+1) := ⟨hw.1,by linarith [hw.2]⟩
  exact ⟨W.value hi,ratio_estimate W hi⟩
end
end HeatKernel.FirstFoot.Layer
