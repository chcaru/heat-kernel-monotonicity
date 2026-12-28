/-
The zero-Hessian center has a cubic saddle, with points on both sides in every neighborhood.
-/
import ClassicalGroups.CubicQuartic

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.EdgeJets
noncomputable section

open Wronskians Gaussian Lattice ShortTime

variable {m n : ℕ} {T t D : ℝ}


variable {f : ℝ → ℝ}

theorem descending (h : AnalyticAt ℝ f 0) (hs : ∀ᶠ x in 𝓝[>] (0:ℝ), deriv f x < 0) :
    ∀ᶠ x in 𝓝[>] (0:ℝ), f x < f 0 := by
  obtain ⟨r,hr,ha⟩ := Metric.eventually_nhds_iff.mp
    (h.eventually_analyticAt.and (eventually_nhdsWithin_iff.mp hs))
  filter_upwards [Ioo_mem_nhdsGT hr] with x hx
  have hm (y : ℝ) (hy : y ∈ Set.Icc 0 x) : dist y 0 < r := by
    rw [Real.dist_eq,sub_zero,abs_of_nonneg hy.1];exact hy.2.trans_lt hx.2
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 x)
    (show ContinuousOn f _ from fun y hy => (ha (hm y hy)).1.continuousAt.continuousWithinAt)
    _ (Set.left_mem_Icc.mpr hx.1.le) (Set.right_mem_Icc.mpr hx.1.le) hx.1
  rw [interior_Icc]
  exact fun y hy => (ha (hm y ⟨hy.1.le,hy.2.le⟩)).2 hy.1

theorem cubic_side (hf : AnalyticAt ℝ f 0) (h1 : J 1 f = 0) (h2 : J 2 f = 0)
    (h3 : J 3 f < 0) : ∀ᶠ x in 𝓝[>] (0:ℝ), f x < f 0 := by
  simp only [J,iteratedDeriv_succ,iteratedDeriv_zero] at h1 h2 h3
  have he := descending hf.deriv.deriv (Eventually.filter_mono nhdsWithin_le_nhds
    (hf.deriv.deriv.deriv.continuousAt.eventually (gt_mem_nhds h3)))
  simp only [h2] at he
  apply descending hf
  simpa only [h1] using descending hf.deriv he

theorem both_sides (hf : AnalyticAt ℝ f 0) (h1 : J 1 f = 0) (h2 : J 2 f = 0)
    (h3 : J 3 f < 0) : ∀ᶠ x in 𝓝[>] (0:ℝ), f x < f 0 ∧ f 0 < f (-x) := by
  have hh : AnalyticAt ℝ (fun x => -f (-x)) 0 := by
    apply AnalyticAt.neg
    exact AnalyticAt.comp (by simpa using hf : AnalyticAt ℝ f (-(0:ℝ))) (by fun_prop)
  have he (k : ℕ) : J k (fun x => -f (-x)) = -((-1:ℝ)^k * J k f) := by
    rw [J,iteratedDeriv_fun_neg,iteratedDeriv_comp_neg,neg_zero,smul_eq_mul,J]
  have ha := cubic_side hh (by rw [he,h1];simp) (by rw [he,h2];simp) (by rw [he];norm_num;exact h3)
  simpa using (cubic_side hf h1 h2 h3).and ha


theorem point_continuous (m : ℕ) : Continuous (pointAt m) := by
  apply continuous_const.mul
  apply continuous_induced_rng.mpr
  exact continuous_iff_continuousAt.mpr fun x =>
    (Turns.velocity (axis m) (tangent m).path x).continuousAt

theorem saddle (h : Peak (m+1) T) (hc : J 3 (K m T) < 0)
    (U : Set (Turns.SU (m+1))) (hu : U ∈ 𝓝 (Transitions.scalar (0:Fin (m+1)) 1)) :
    ∃ a ∈ U, ∃ b ∈ U, Weyl.density (π^2/T) a < Weyl.density (π^2/T) (Transitions.scalar (0:Fin (m+1)) 1) ∧
      Weyl.density (π^2/T) (Transitions.scalar (0:Fin (m+1)) 1) < Weyl.density (π^2/T) b := by
  have hp := (point_continuous m).continuousAt (x := 0)
  rw [← point_zero] at hu
  have he := hp.eventually hu
  have hn : ∀ᶠ x in 𝓝 (0:ℝ), pointAt m (-x) ∈ U := by
    exact (show Tendsto (fun x : ℝ => -x) (𝓝 0) (𝓝 0) by simpa using
      (continuous_neg.continuousAt.tendsto (x := (0:ℝ)))).eventually he
  obtain ⟨x,hx,ha,hb⟩ := ((both_sides (K_analytic h.plateau.toWindow) (first m h.pos)
    (second_zero h) hc).and (Eventually.filter_mono nhdsWithin_le_nhds (he.and hn))).exists
  rw [← point_zero]
  exact ⟨_,ha,_,hb,hx⟩
end
end HeatKernel.FirstFoot.EdgeJets
