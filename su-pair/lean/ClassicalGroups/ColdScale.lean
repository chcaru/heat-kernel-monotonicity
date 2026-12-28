/-
A fixed-degree family giving positive endpoint rise at distance of order t from the foot.
-/
import ClassicalGroups.ColdSlope

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cold
noncomputable section

open Wronskians ShortTime EdgeJets

variable {m n p q r : ℕ} {T x y D R c A : ℝ} {s : ℂ}

def scaleLead (p : ℕ) (c : ℝ) :=
  distanceFactor (p+1) c*(beta p-2*↑(p+1:ℕ)*c)

theorem scale_estimate (hp : 3 ≤ p+1) (hc : 0 < c) :
    ∃ C > (0:ℝ), ∀ᶠ T in atTop,
    let D := offset (p+1) c T
    0 < K (p+1) T D ∧
      |Layer.radial (p+1) T D/K (p+1) T D - scaleLead p c/T| ≤ C/T^2 := by
  obtain ⟨R,hR,A,hA,hW⟩ := cold_bounds hp
  obtain ⟨C,hC,h⟩ := quotient hp hc hR hA
  have hh := near (show 0 < p+1 by omega) c
  have hi : 0 < distanceFactor (p+1) c := by unfold distanceFactor;positivity
  refine ⟨distanceFactor (p+1) c*C,by positivity,?_⟩
  filter_upwards [hW,h,hh.eventually (Metric.ball_mem_nhds _ hR)] with T w hq hd
  have ht := w.positive
  obtain ⟨hb,hu⟩ := hq w
  obtain ⟨hk,he⟩ := radial_eq w hd hb
  intro D
  refine ⟨hk,?_⟩
  rw [he,scaleLead]
  rw [show -(distanceFactor (p+1) c/T)*(2*↑(p+1:ℕ)*c+deriv (totalB p T) D/totalB p T D) -
    distanceFactor (p+1) c*(beta p-2*↑(p+1:ℕ)*c)/T =
    -(distanceFactor (p+1) c/T)*(deriv (totalB p T) D/totalB p T D+beta p) by ring,
    abs_mul,abs_neg,abs_of_pos (div_pos hi ht)]
  exact (mul_le_mul_of_nonneg_left hu (div_pos hi ht).le).trans_eq (by ring)

theorem scaled_rise (hp : 3 ≤ p+1) (hc : 0 < c)
    (hu : c < beta p/(2*↑(p+1:ℕ))) :
    ∃ C > (0:ℝ), ∀ᶠ T in atTop,
    let D := offset (p+1) c T
    D ∈ Set.Ioo (0:ℝ) 1 ∧ 0 < K (p+1) T D ∧
      0 < Layer.radial (p+1) T D/K (p+1) T D ∧
      |Layer.radial (p+1) T D/K (p+1) T D -
       ↑(p+1+1:ℕ)*c/T*(beta p-2*↑(p+1:ℕ)*c)| ≤ C/T^2 := by
  obtain ⟨C,hC,h⟩ := scale_estimate hp hc
  have he : 0 < scaleLead p c := by
    have hb := (lt_div_iff₀ (by positivity)).mp hu
    unfold scaleLead distanceFactor
    exact mul_pos (by positivity) (by linarith)
  have hi : Set.Ioo (0:ℝ) 1 ∈ 𝓝 (foot (p+1)) := Ioo_mem_nhds (foot_range hp).1
    (by linarith [(foot_range hp).2])
  refine ⟨C,hC,?_⟩
  filter_upwards [h,(near (show 0 < p+1 by omega) c).eventually hi,
    eventually_gt_atTop (C/scaleLead p c),eventually_gt_atTop (0:ℝ)] with T hw hd ht hT
  intro D
  refine ⟨hd,hw.1,?_,?_⟩
  · have hl : C/T^2 < scaleLead p c/T := by
      rw [div_lt_div_iff₀ (by positivity) hT]
      nlinarith only [mul_lt_mul_of_pos_right ((div_lt_iff₀ he).mp ht) hT]
    exact lt_of_lt_of_le (sub_pos.mpr hl) (by
      unfold D
      linarith only [(abs_le.mp hw.2).1])
  rw [div_mul_eq_mul_div]
  exact hw.2
end
end HeatKernel.FirstFoot.Cold
