/-
Obtain the moving-source logarithmic speed comparison from spatial estimates alone.
-/
import PolarHeat.BridgeControls
import PolarHeat.LogControl

open Filter Metric Real
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    {G V F : ℝ → D → ℝ} {d t : ℝ} {b : ℕ} {x : D}

namespace LogControl
variable (h : LogControl G)

open Bridge

include h
theorem speed (ev : ∀ t, 0 < t → Function.Even (G t)) :
    SpeedComparison G := by
  have hh : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, ‖x‖ < h.r →
      ∃ A : D →L[ℝ] ℝ, HasFDerivAt (fun y => 4*t * log (G t y) + ‖y‖^2) A x ∧
        ‖A‖ ≤ 4*t*(h.B*h.r) := by
    filter_upwards [h.data,self_mem_nhdsWithin] with t ht hp x hx
    change 0 < t at hp
    have h₀ := ht.1 0 (mem_closedBall_self h.radius.le)
    have hz : fderiv ℝ (h.H t) 0 = 0 := by
      ext v
      have hv : Tendsto (fun s : ℝ => (0:D)+s • v) (𝓝 0) (𝓝 0) := by
        simpa using! ((show Continuous (fun s : ℝ => (0:D)+s • v) by fun_prop).tendsto 0)
      have hn := hv.neg
      rw [neg_zero] at hn
      have he := (fixed_line h₀.1 v).unique ((fixed_line h₀.1 (-v)).congr_of_eventuallyEq (by
        filter_upwards [hv.eventually h₀.2,hn.eventually h₀.2] with s ha hb
        simp only [zero_add,smul_neg,norm_neg,ev _ hp _] at ha hb ⊢
        exact ha.trans hb.symm))
      rw [map_neg] at he
      change _ = (0:ℝ)
      linarith
    have hi : x ∈ closedBall (0:D) h.r := by simpa [mem_closedBall] using hx.le
    obtain ⟨ha,hb⟩ := ht.1 x hi
    refine ⟨_,((ha.hasFDerivAt.sub_const (h.c t)).const_mul (4*t)).congr_of_eventuallyEq ?_,?_⟩
    · filter_upwards [hb] with y hy
      rw [hy]
      field_simp
      ring
    have hc := ht.2 x hi 0 (mem_closedBall_self h.radius.le)
    rw [hz,sub_zero,sub_zero] at hc
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ 4*t)]
    exact mul_le_mul_of_nonneg_left (hc.trans
      (mul_le_mul_of_nonneg_left hx.le h.positive.le)) (by positivity)
  refine ⟨h.r,h.radius,?_⟩
  intro m hm
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), 4*t*(h.B*h.r) < m/2 :=
    (show ContinuousWithinAt (fun t => 4*t*(h.B*h.r)) (Set.Ioi (0:ℝ)) 0 from
      (by fun_prop : Continuous (fun t : ℝ => 4*t*(h.B*h.r))).continuousWithinAt).tendsto.eventually
        (gt_mem_nhds (by simpa using half_pos hm))
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hh.and he)
  refine ⟨δ,hδ,?_⟩
  intro t ht u hu x hx
  obtain ⟨A,hA,ha⟩ := (hd ht).1 x hx
  obtain ⟨B,hB,hb⟩ := (hd hu).1 x hx
  refine ⟨A-B,?_,(norm_sub_le _ _).trans_lt ?_⟩
  · simpa only [Pi.sub_def,add_sub_add_right_eq_sub] using hA.sub hB
  linarith [(hd ht).2,(hd hu).2]

end LogControl
end
end PolarHeat.Riemann
