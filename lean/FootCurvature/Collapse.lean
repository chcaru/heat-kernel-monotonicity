/-
Any nonzero subsequential width gives a fixed pair on the limiting
minimizer. That comparison has the opposite strict sign at early times.
-/
import FootCurvature.Linear
import CommonRay.Straight
import CommonRay.Varadhan

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open Turns Weyl MatrixHeat

open CommonRay Geometric Wronskians MetricHeat

variable {d : ℕ} {t a e : ℝ}
variable {u v : ℕ → ℝ}

def Test (d : ℕ) (u v : ℕ → ℝ) : Prop :=
  ∃ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ k in atTop,
    lane d t (projection d-u k) (1-v k) ≤ lane d t (projection d-u k) 1

theorem fixed_comparison (hd : 2 ≤ d) (ha : a ∈ Set.Ioc (0:ℝ) 1) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), lane d t (projection d) 1 < lane d t (projection d) (1-a) := by
  have hn : 0 < d+2 := by omega
  obtain ⟨B,h⟩ := coordinates_exist hn
  obtain ⟨hp,hp'⟩ := projection_bounds hd
  obtain ⟨hR,hγ⟩ := axis_segment h
    (show projection d ∈ Set.Ioo (0:ℝ) 1 from ⟨hp,by linarith⟩)
  have hr := mul_nonneg (sub_nonneg.mpr ha.2) hR.le
  have hl := mul_lt_of_lt_one_left hR (sub_lt_self 1 ha.1)
  have hh := ordered_pair hn h 1 (hγ 1).1 (hγ 1).2.1 hr hl le_rfl
  simpa only [lane,heat,inv_one,one_mul,div_self hR.ne',mul_div_cancel_right₀ _ hR.ne'] using hh

theorem collapse (hd : 2 ≤ d) (hu : Tendsto u atTop (𝓝 0))
    (hv : ∀ k, v k ∈ Set.Ioc (0:ℝ) 1) (hs : Test d u v) : Tendsto v atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ he => Eventually.of_forall fun k => he.trans (hv k).1,?_⟩
  intro e he
  by_contra hl
  have hf : ∃ᶠ k in atTop, v k ∈ Set.Icc e 1 := by
    apply (not_eventually.mp hl).mono
    exact fun k hk => ⟨le_of_not_gt hk,(hv k).2⟩
  obtain ⟨a,ha,j,hj,hv'⟩ := isCompact_Icc.tendsto_subseq' hf
  have ht := fixed_comparison hd (show a ∈ Set.Ioc (0:ℝ) 1 from ⟨he.trans_le ha.1,ha.2⟩)
  obtain ⟨t,hs',ht',ht''⟩ := (hs.and_eventually (ht.and self_mem_nhdsWithin)).exists
  have hy := (hu.comp hj.tendsto_atTop).const_sub (projection d)
  rw [sub_zero] at hy
  have hc := (density_cont (n := d+2) (by omega) ht'').comp (onAxis_cont d)
  have h₁ := (hc.tendsto _).comp (hy.prodMk_nhds (hv'.const_sub 1))
  have h₂ := (hc.tendsto _).comp (hy.prodMk_nhds (tendsto_const_nhds (x := (1:ℝ))))
  have hmem := hj.tendsto_atTop.eventually hs'
  simp only [Function.comp_def] at h₁ h₂
  apply ht'.not_ge
  exact le_of_tendsto_of_tendsto h₁ h₂ hmem

end
end HeatKernel.FirstFoot.FootCurvature
