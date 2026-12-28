/-
Uniform second derivative test on a finite dimensional subspace, proved along normalized rays.
-/
import ClassicalGroups.ScalarHessian

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section



variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : V → ℝ}

theorem second_test_line (hf : ContDiff ℝ 2 f) (c : ℝ) (v : V) (hd : fderiv ℝ f 0 v = 0)
    {r : ℝ} (hr : 0 < r) (hp : ∀ s ∈ Set.Ioo (0:ℝ) r, 0 < c * second f (s • v) v v) :
    c * f 0 < c * f (r • v) := by
  let F := fun s : ℝ => c * f (s • v)
  let D := fun s : ℝ => c * fderiv ℝ f (s • v) v
  have hdF (s : ℝ) : HasDerivAt F (D s) s := by
    simpa only [F,D,zero_add] using
      (d_line (hf.differentiable (by norm_num)) 0 v s).const_mul c
  have hdD (s : ℝ) : HasDerivAt D (c * second f (s • v) v v) s := by
    simpa only [D,zero_add] using (d_field hf 0 v v s).const_mul c
  have hm : StrictMonoOn D (Set.Icc 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s _ => (hdD s).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro s hs
    rw [(hdD s).deriv]
    exact hp s hs
  have hn : StrictMonoOn F (Set.Icc 0 r) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun s _ => (hdF s).continuousAt.continuousWithinAt)
    rw [interior_Icc]
    intro s hs
    rw [(hdF s).deriv,← show D 0 = 0 by simp [D,hd]]
    exact hm ⟨le_rfl,hr.le⟩ ⟨hs.1.le,hs.2.le⟩ hs.1
  simpa only [F,zero_smul] using hn ⟨le_rfl,hr.le⟩ ⟨hr.le,le_rfl⟩ hr

theorem second_test [FiniteDimensional ℝ V] (S : Submodule ℝ V)
    (hf : ContDiff ℝ 2 f) (c : ℝ) (hd : ∀ v ∈ S, fderiv ℝ f 0 v = 0)
    (hp : ∀ v ∈ S, v ≠ 0 → 0 < c * second f 0 v v) :
    ∀ᶠ x in 𝓝 (0 : V), x ∈ S → x ≠ 0 → c * f 0 < c * f x := by
  have hc : Continuous (second f) :=
    (hf.fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero
  have he : ∀ᶠ r : ℝ in 𝓝 0, ∀ v ∈ (S : Set V) ∩ Metric.sphere (0:V) 1,
      0 < c * second f (r • v) v v := by
    apply ((isCompact_sphere (0:V) 1).inter_left
      S.closed_of_finiteDimensional).eventually_forall_of_forall_eventually
    intro v hv
    have hne : v ≠ 0 := by intro h; simpa [h] using hv.2
    have ha : Continuous (fun p : ℝ × V => c * second f (p.1 • p.2) p.2 p.2) :=
      continuous_const.mul (((hc.comp (continuous_fst.smul continuous_snd)).clm_apply
        continuous_snd).clm_apply continuous_snd)
    exact ha.continuousAt.eventually (lt_mem_nhds (by simpa using hp v hv.1 hne))
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp he
  filter_upwards [Metric.ball_mem_nhds (0 : V) hδ] with x hx hs hn
  have h0 := norm_pos_iff.mpr hn
  let v := ‖x‖⁻¹ • x
  have hv : v ∈ S := S.smul_mem _ hs
  have hw : v ∈ Metric.sphere (0:V) 1 := by simp [v,norm_smul,h0.ne']
  have hh := second_test_line hf c v (hd _ hv) h0 (fun s h' => h
    (show dist s 0 < δ by
      rw [Real.dist_eq,sub_zero,abs_of_pos h'.1]
      exact h'.2.trans (by simpa using hx)) v ⟨hv,hw⟩)
  simpa [v,smul_inv_smul₀ h0.ne'] using hh
end
end HeatKernel.FirstFoot.Transitions
