/-
Short-time rapid decay for first derivatives off the pole, locally
uniform in the spatial point. Check joint continuity for positive
time separately.
-/
import CommonRay.Gradient

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

variable {t : ℝ} {X : Mat n}

theorem slow_diagonal (hn : 0 < n) :
    ∃ A : ℝ, Tendsto (fun t => t^(n^2-1) * density (t/2) (1:SU n)) (𝓝[>] 0) (𝓝 A) := by
  have hc : Continuous fun t : ℝ => (2*√(t/2))^(n^2-1) := by fun_prop
  refine ⟨_,(((hc.tendsto 0).mono_left nhdsWithin_le_nhds).mul
    ((diagonal_limit hn).comp half_time)).congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  have he : 2*√(t/2)*√(t/2) = t := by
    rw [mul_assoc,Real.mul_self_sqrt (half_pos (Set.mem_Ioi.mp ht)).le,mul_div_cancel₀ _ two_ne_zero]
  rw [Function.comp_apply,← mul_assoc,← mul_pow,he]

theorem gradient_rapid (hn : 0 < n) (hX : Tangent X) (k : ℕ) (g : SU n) (hg : g ≠ 1) :
    Tendsto (fun p : ℝ × SU n => velocity hn X p.1 p.2 / p.1^k)
      ((𝓝[>] 0) ×ˢ 𝓝 g) (𝓝 0) := by
  obtain ⟨A,ha⟩ := slow_diagonal hn
  let D := n^2-1
  have hl := (((ha.comp (tendsto_fst (g := 𝓝 g))).const_mul (4*cost X)).mul
    (rapid hn (D+1+k*2) g hg)).sqrt
  rw [mul_zero,Real.sqrt_zero] at hl
  apply squeeze_zero_norm' _ hl
  filter_upwards [tendsto_fst.eventually self_mem_nhdsWithin] with p ht
  have ht' : 0 < p.1 := ht
  rw [Real.norm_eq_abs]
  apply Real.abs_le_sqrt
  rw [Function.comp_apply,pow_add,pow_add,pow_mul,pow_one,div_pow]
  refine (div_le_div_of_nonneg_right (gradient hn ht' hX p.2) (sq_nonneg _)).trans_eq ?_
  unfold D
  field_simp

theorem velocity_joint (hn : 0 < n) (ht : 0 < t) (X : Mat n) (g : SU n) :
    velocity hn X t g = (fderiv ℝ (joint hn) (t,g.val) ((0:ℝ),g.val * X)).re := by
  have hh := ((joint_smooth hn (t,trajectory g.val X 0) ht).differentiableAt (by simp)).hasFDerivAt
  have hd := hh.comp_hasDerivAt 0 ((hasDerivAt_const (0:ℝ) t).prodMk
    (trajectory_deriv g.val X 0))
  have he := (along_diff (extend hn ht).smooth X g.val 0).unique hd
  rw [trajectory_zero] at he
  exact congrArg Complex.re he

theorem velocity_cont (hn : 0 < n) (X : Mat n) :
    ContinuousOn (fun p : ℝ × SU n => velocity hn X p.1 p.2) (Set.Ioi 0 ×ˢ Set.univ) := by
  have he : ContinuousOn (fun p : ℝ × SU n =>
      (fderiv ℝ (joint hn) (insertGroup p) ((0:ℝ),p.2.val * X)).re)
      (Set.Ioi 0 ×ˢ Set.univ) := by
    intro p hp
    have hc := (joint_smooth hn (insertGroup p) hp.1).continuousAt_fderiv (by simp)
    have hd : Continuous (fun p : ℝ × SU n => ((0:ℝ),p.2.val * X)) :=
      continuous_const.prodMk ((continuous_subtype_val.comp continuous_snd).mul continuous_const)
    exact (Complex.continuous_re.continuousAt.comp
      ((hc.comp insert_cont.continuousAt).clm_apply hd.continuousAt)).continuousWithinAt
  exact he.congr fun p hp => velocity_joint hn hp.1 X p.2

end
end HeatKernel.FirstFoot.CommonRay
