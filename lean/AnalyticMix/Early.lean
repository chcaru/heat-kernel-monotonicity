/-
Analytic continuation of the off-pole short-time bound in
exponential coordinates, with a possible loss in the exponent.
-/
import AnalyticMix.Patch
import AnalyticMix.Barrier
import AnalyticMix.FieldGrowth
import CommonRay.Measure

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open Turns Weyl MatrixHeat

open Metric MetricHeat MeasureTheory CommonRay

variable {n d : ℕ} {X : Fin d → Mat n} {g : SU n} {r t : ℝ} {ν : Measure ℝ}

theorem first_bound (hn : 2 ≤ n) (h : Axes X) (hg : g ≠ 1) :
    ∃ b : ℝ, 0 < b ∧ ∃ r : ℝ, 0 < r ∧ ∀ᶠ t in 𝓝[>] (0:ℝ),
      ∀ z ∈ closedBall (0:Plane d) r,
      ‖early (by omega : 0 < n) X g t z‖ ≤ CommonRay.damp b t := by
  have hp : 0 < n := by omega
  obtain ⟨A,ha,U,hu,c,hc,he⟩ := (kernel_bounds hn).initial g hg
  have hv : h.patch g ⁻¹' U ∈ 𝓝 0 := (h.patch_continuous g).continuousAt
    (by rwa [h.patch_zero])
  obtain ⟨R,hr,hu'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hv
  obtain ⟨D,hd⟩ := patch_bounded X g
  obtain ⟨B,hb,hb'⟩ := field_growth hp D
  obtain ⟨s,hs,hs'⟩ := small_height ha hb
  let r := min R 1
  have hr' : 0 < r := lt_min hr zero_lt_one
  refine ⟨A/2,half_pos ha,s*(r/2),mul_pos hs.1 (half_pos hr'),?_⟩
  filter_upwards [self_mem_nhdsWithin,hb',mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds hc.1)] with t ht hm ht'
  have ht0 : 0 < t := ht
  refine lift_bound ha hb ht0 ((early_smooth hp X g ht0).differentiable (by simp))
    hr' ?_ ?_ hs hs'
  · intro z hz
    exact hm _ (hd z (closedBall_subset_closedBall (min_le_right _ _) hz))
  intro x hx
  rw [early_real hp h g ht0,Complex.norm_real,Real.norm_eq_abs]
  exact he t ⟨ht,ht'⟩ _ (hu' (closedBall_subset_closedBall (min_le_left _ _) hx))

theorem early_control (hn : 2 ≤ n) (h : Axes X) (hg : g ≠ 1) :
    ∃ b : ℝ, 0 < b ∧ ∃ r : ℝ, 0 < r ∧ ∃ C, ∀ t ∈ Set.Ioo (0:ℝ) 1,
      ∀ z ∈ closedBall (0:Plane d) r,
      ‖early (by omega : 0 < n) X g t z‖ ≤ C * envelope n b t := by
  have hp : 0 < n := by omega
  obtain ⟨b,hb,r,hr,he⟩ := first_bound hn h hg
  obtain ⟨a,ha,hc⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  let S := Set.Icc (min a 1) 1 ×ˢ closedBall (0:Plane d) r
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_closedBall _ _)
  have ht (p : ℝ × Plane d) (h : p ∈ S) : 0 < p.1 := (lt_min ha zero_lt_one).trans_le h.1.1
  have hj : ContinuousOn (fun p : ℝ × Plane d => ‖early hp X g p.1 p.2‖ /
      CommonRay.damp b p.1) S :=
    ((early_joint hp X g).mono (fun p h => ⟨ht p h,Set.mem_univ _⟩)).norm.div
      (Real.continuous_exp.comp_continuousOn (continuousOn_const.div
        continuous_fst.continuousOn (fun p h => (ht p h).ne')))
      (fun _ _ => (damp_pos _ _).ne')
  obtain ⟨p,_,hm⟩ := hS.exists_isMaxOn ⟨(1,0),Set.right_mem_Icc.mpr
    (min_le_right _ _),mem_closedBall_self hr.le⟩ hj
  let C := ‖early hp X g p.1 p.2‖ / CommonRay.damp b p.1
  refine ⟨b,hb,r,hr,max 1 C,?_⟩
  intro t h1 z hz
  rw [CommonRay.envelope,if_neg h1.2.not_ge]
  rcases lt_or_ge t a with hl|hl
  · exact (hc (show t ∈ Set.Ioo 0 a from ⟨h1.1,hl⟩) z hz).trans
      (le_mul_of_one_le_left (damp_pos _ _).le (le_max_left _ _))
  have hu : (t,z) ∈ S := ⟨⟨(min_le_left _ _).trans hl,h1.2.le⟩,hz⟩
  exact (div_le_iff₀ (damp_pos _ _)).mp ((hm hu).trans (le_max_right 1 C))

end
end HeatKernel.FirstFoot.AnalyticMix
