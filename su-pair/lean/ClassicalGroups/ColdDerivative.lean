/-
Restriction of the holomorphic remainder gives a uniform first derivative estimate.
-/
import ClassicalGroups.FootDisk

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Cold
noncomputable section

open Wronskians ShortTime EdgeJets

variable {m n p q r : ℕ} {T x y D R c A : ℝ} {s : ℂ}

structure Bounds (p : ℕ) (T R A : ℝ) : Prop where
  positive : 0 < T
  radius : 0 < R
  budget : 0 < A
  size : ∀ D ∈ Metric.ball (foot (p+1)) R,
    |remainderR p T D| ≤ A/T ∧ |deriv (remainderR p T) D| ≤ A/T
  regular : ∀ D ∈ Metric.ball (foot (p+1)) R, AnalyticAt ℝ (remainderR p T) D
  nozero : ∀ D ∈ Metric.ball (foot (p+1)) R, sin (π*D) ≠ 0

theorem uniform_bound (d : Disk (p+1) R c) (W : Window (p+1+1) (T/2)) :
    let L := p.factorial*stripCost p/c^(p+1)
    Bounds p T (R/2) (L+L/(R/2)) := by
  let L := p.factorial*stripCost p/c^(p+1)
  have hL : 0 < L := by
    have := stripCost_pos p
    have := d.floor
    unfold L
    positivity
  have hT : 0 < T := by linarith [W.pos]
  have hr : 0 < R/2 := by linarith [d.radius]
  have hh (D : ℝ) (hd : D ∈ Metric.ball (foot (p+1)) (R/2)) :
      Metric.closedBall (D:ℂ) (R/2) ⊆ Metric.ball (foot (p+1):ℂ) R := by
    apply Metric.closedBall_subset_ball'
    rw [Metric.mem_ball,Real.dist_eq] at hd
    rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    linarith
  have hb := correction_bound d W
  have hi (D : ℝ) (hd : D ∈ Metric.ball (foot (p+1)) (R/2)) :=
    hh D hd (Metric.mem_closedBall_self hr.le)
  refine ⟨hT,hr,add_pos hL (by positivity),?_,?_,?_⟩
  · intro D hd
    have ha := (hb.1.differentiableAt (Metric.isOpen_ball.mem_nhds (hi D hd))).hasDerivAt
    have hder : HasDerivAt (remainderR p T) (deriv (correction p T) D).re D :=
      ha.real_of_complex
    constructor
    · exact ((Complex.abs_re_le_norm _).trans (hb.2 _ (hi D hd))).trans
        (div_le_div_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hT.le)
    rw [hder.deriv]
    have he := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr
      (hb.1.diffContOnCl_ball (hh D hd)) (fun s hs =>
        hb.2 s (hh D hd (Metric.sphere_subset_closedBall hs)))
    refine ((Complex.abs_re_le_norm _).trans he).trans ?_
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_left hL.le) hT.le
  · intro D hd
    have hx := hb.1.analyticAt (Metric.isOpen_ball.mem_nhds (hi D hd))
    exact (Complex.reCLM.analyticAt _).comp
      ((hx.restrictScalars (𝕜:=ℝ)).comp (Complex.ofRealCLM.analyticAt D))
  intro D hd h
  have hs := d.sine _ (hi D hd)
  rw [← Complex.ofReal_mul,← Complex.ofReal_sin,h,Complex.ofReal_zero,norm_zero] at hs
  exact d.floor.not_ge hs

theorem cold_bounds (hp : 3 ≤ p+1) :
    ∃ R > (0:ℝ), ∃ A > (0:ℝ), ∀ᶠ T in atTop, Bounds p T R A := by
  obtain ⟨R,c,d⟩ := disk_exists hp
  let L := p.factorial*stripCost p/c^(p+1)
  have hL : 0 < L := by
    have := stripCost_pos p
    have := d.floor
    unfold L
    positivity
  have hr := d.radius
  refine ⟨R/2,by positivity,L+L/(R/2),by positivity,?_⟩
  filter_upwards [(tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2)).eventually
    (window_fixed (p+1+1))] with T ht
  exact uniform_bound d ht
end
end HeatKernel.FirstFoot.Cold
