/-
A local diagonal parametrix gives the Lipschitz estimate on each corrected spatial derivative.
-/
import PolarHeat.PeriodSandwich
import PolarHeat.PoleControl

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE MeasureTheory Metric Module Deck

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M} {x : V}

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite


variable {G : ℝ → V → ℝ} {t : ℝ} {H : ℝ × V → ℝ}

/-- A local C² extension of the logarithm with its Gaussian and
space-independent normalization removed. -/
def DiagonalExtension (G : ℝ → V → ℝ) :=
  ∃ (H : ℝ × V → ℝ) (c : ℝ → ℝ), ContDiffAt ℝ 2 H 0 ∧
    ∀ᶠ z in 𝓝 (0:ℝ × V), 0 < z.1 →
      H z = log (G z.1 z.2) + ‖z.2‖^2/(4*z.1) - c z.1

lemma corrected_derivative {c : ℝ} (hd : DifferentiableAt ℝ H (t,x))
    (he : ∀ᶠ y in 𝓝 x, H (t,y) = log (G t y) + ‖y‖^2/(4*t) - c)
    (hg : DifferentiableAt ℝ (G t) x) (hp : 0 < G t x) (v : V) :
    correction G t x v = fderiv ℝ H (t,x) (0,v) := by
  have hu : HasDerivAt (fun s : ℝ => x+s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have h₁ := (fixed_line hg v).log (by simpa using hp.ne')
  have h₂ := (h₁.add ((hu.inner ℝ hu).div_const (4*t))).sub_const c
  have h₃ := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ)
    ((hasDerivAt_const (0:ℝ) t).prodMk hu) (by simp)
  have h₄ : Tendsto (fun s : ℝ => x+s • v) (𝓝 0) (𝓝 x) := by simpa using! hu.continuousAt.tendsto
  have h₅ := h₂.unique (h₃.congr_of_eventuallyEq (by
    filter_upwards [h₄.eventually he] with u h
    simp only [Function.comp_apply,Pi.add_apply,h,real_inner_self_eq_norm_sq]))
  simp only [zero_smul,add_zero,real_inner_comm x v] at h₅
  rw [← h₅,correction,real_inner_comm x v]
  ring

lemma DiagonalExtension.near (h : DiagonalExtension G)
    (hp : ∀ t, 0 < t → ∀ x, 0 < G t x)
    (hg : ∀ t, 0 < t → Differentiable ℝ (G t)) :
    ∃ r : ℝ, 0 < r ∧ NearSource G r := by
  obtain ⟨H,c,hd,he⟩ := h
  obtain ⟨C,U,hU,hC⟩ := (hd.fderiv_right (m := 1) (by norm_num)).exists_lipschitzOnWith
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff_ball.mp
    (((hd.eventually (by norm_num)).and he.eventually_nhds).and
      (show ∀ᶠ z in 𝓝 (0:ℝ × V), z ∈ U from hU))
  refine ⟨r/2,half_pos hr,?_⟩
  intro p
  refine ⟨C * ‖((0:ℝ),p)‖,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)]
    with t ht ht' x hx y hy
  change 0 < t at ht
  have local_mem (z : V) (hz : ‖z‖ ≤ r/2) : (t,z) ∈ ball (0:ℝ × V) r := by
    rw [Metric.mem_ball,dist_zero_right,Prod.norm_def,Real.norm_of_nonneg ht.le]
    exact max_lt ht' (hz.trans_lt (half_lt_self hr))
  have eq (z) (hz : ‖z‖ ≤ r/2) : correction G t z p = fderiv ℝ H (t,z) (0,p) := by
    obtain ⟨⟨ha,hb⟩,-⟩ := h _ (local_mem _ hz)
    have hh : Tendsto (fun u => (t,u)) (𝓝 z) (𝓝 (t,z)) := tendsto_const_nhds.prodMk_nhds tendsto_id
    exact corrected_derivative (c := c t) (ha.differentiableAt (by norm_num))
      ((hh.eventually hb).mono fun _ he => he ht) (hg _ ht _) (hp _ ht _) p
  have hi := hC.dist_le_mul _ (h _ (local_mem _ hx)).2 _ (h _ (local_mem _ hy)).2
  rw [dist_eq_norm,Prod.dist_eq,dist_self,max_eq_right dist_nonneg,dist_eq_norm] at hi
  rw [eq _ hx,eq _ hy,← _root_.sub_apply,← Real.norm_eq_abs,mul_right_comm]
  exact (ContinuousLinearMap.le_opNorm ..).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
end
end PolarHeat
