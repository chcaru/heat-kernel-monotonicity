/-
The corrected logarithm controls radial derivatives of differences at two small times.
-/
import PolarHeat.PoleExtension

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open PDE MeasureTheory Metric Module

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M}
    {a b x y : X} {r t s h : ℝ}


lemma DiagonalExtension.gradient {G : ℝ → V → ℝ} (h : DiagonalExtension G) :
    ∃ r > (0:ℝ), ∃ B > (0:ℝ), ∀ t ∈ Set.Ioo (0:ℝ) r, ∀ x : V, ‖x‖ < r →
      ∃ A : V →L[ℝ] ℝ,
        HasFDerivAt (fun y => 4*t * log (G t y) + ‖y‖^2) A x ∧ ‖A‖ ≤ B*t := by
  obtain ⟨H,c,hH,hc⟩ := h
  let C := ‖fderiv ℝ H 0‖+1
  let P := (0 : V →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ V)
  have hC : 0 < C := by unfold C; positivity
  have hv : ∀ᶠ z in 𝓝 (0 : ℝ × V), ‖fderiv ℝ H z‖ < C :=
    ((hH.continuousAt_fderiv (by norm_num)).norm.tendsto).eventually
      (gt_mem_nhds (show ‖fderiv ℝ H 0‖ < C by unfold C; linarith))
  obtain ⟨ρ,hρ,hz⟩ := Metric.eventually_nhds_iff.mp
    ((hH.eventually (by norm_num)).and (hv.and hc.eventually_nhds))
  refine ⟨ρ,hρ,4*C*(‖P‖+1),by positivity,?_⟩
  intro t ht x hx
  obtain ⟨hd,hb,he⟩ := hz (y := (t,x)) (by
    rw [dist_zero_right,Prod.norm_def,Real.norm_eq_abs,abs_of_pos ht.1]
    exact max_lt ht.2 hx)
  have hp : HasFDerivAt (fun y : V => (t,y)) P x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have hf := (hd.differentiableAt (by norm_num)).hasFDerivAt.comp x hp
  refine ⟨_,((hf.add_const (c t)).const_mul (4*t)).congr_of_eventuallyEq ?_,?_⟩
  · filter_upwards [hp.continuousAt.eventually he] with y hy
    simp only [Function.comp_apply,hy ht.1]
    have := ht.1
    field_simp
    ring
  rw [norm_smul,Real.norm_of_nonneg (mul_pos (by norm_num) ht.1).le]
  refine (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
    (by linarith [ht.1])).trans ?_
  have h₁ := mul_le_mul hb.le (show ‖P‖ ≤ ‖P‖+1 by linarith) (norm_nonneg P) hC.le
  exact (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ 4*t by linarith [ht.1])).trans_eq (by ring)

lemma DiagonalExtension.difference {G : ℝ → V → ℝ} (h : DiagonalExtension G) :
    ∃ r > (0:ℝ), ∀ m > (0:ℝ), ∃ δ > (0:ℝ), ∀ t ∈ Set.Ioo 0 δ, ∀ u ∈ Set.Ioo 0 δ,
      ∀ x : V, ‖x‖ < r → ∃ A : V →L[ℝ] ℝ,
        HasFDerivAt (fun y => 4*t * log (G t y) - 4*u * log (G u y)) A x ∧ ‖A‖ < m := by
  obtain ⟨ρ,hρ,B,hB,hg⟩ := h.gradient
  refine ⟨ρ,hρ,fun m hm => ⟨min ρ (m/2/B),by positivity,?_⟩⟩
  intro t ht u hu x hx
  obtain ⟨ht',ht''⟩ := lt_min_iff.mp ht.2
  obtain ⟨hu',hu''⟩ := lt_min_iff.mp hu.2
  obtain ⟨A,ha,h₁⟩ := hg _ ⟨ht.1,ht'⟩ x hx
  obtain ⟨A',ha',h₂⟩ := hg _ ⟨hu.1,hu'⟩ x hx
  refine ⟨A-A',?_,?_⟩
  · simpa only [Pi.sub_def,add_sub_add_right_eq_sub] using ha.sub ha'
  exact (norm_sub_le _ _).trans_lt (by
    linarith [(lt_div_iff₀ hB).mp ht'',(lt_div_iff₀ hB).mp hu''])

end
end PolarHeat
