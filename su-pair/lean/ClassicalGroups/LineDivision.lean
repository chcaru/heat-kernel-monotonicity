/-
A smooth divided difference, defined even on the collision hyperplane.
-/
import ClassicalGroups.ParameterSmooth

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]


def D (v : E) (f : E → ℝ) (z : E) := fderiv ℝ f z v

variable {f : E → ℝ}

theorem diff (h : ContDiff ℝ ∞ f) : Differentiable ℝ f :=
  h.differentiable (by simp)

theorem smooth_D (h : ContDiff ℝ ∞ f) (v : E) : ContDiff ℝ ∞ (D v f) :=
  (h.fderiv_right (by simp : ∞ + 1 ≤ (∞:WithTop ℕ∞))).clm_apply contDiff_const

theorem mixed (h : ContDiff ℝ ∞ f) (u v z : E) : D u (D v f) z = D v (D u f) z := by
  have he (a : E) : fderiv ℝ (D a f) z =
      (fderiv ℝ (fderiv ℝ f) z).flip a := by
    unfold D
    rw [fderiv_clm_apply ((h.fderiv_right (m := ∞) (by simp)).differentiable (by simp) z) (differentiableAt_const a)]
    simp
  rw [D,D,he,he]
  exact h.contDiffAt.isSymmSndFDerivAt (by simpa using MetricHeat.two_le_smooth) |>.eq u v

def quotient (v : E) (d f : E → ℝ) (z : E) :=
  ∫ x in (0:ℝ)..1, D v f (z + ((x-1)*d z) • v)

theorem quotient_smooth [FiniteDimensional ℝ E] {d : E → ℝ} (v : E)
    (hd : ContDiff ℝ ∞ d) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (quotient v d f) := by
  apply integral_smooth (f := fun p : E × ℝ => D v f
    (p.1 + ((p.2-1)*d p.1) • v))
  exact (smooth_D hf v).comp (by fun_prop)

theorem quotient_zero (v : E) {d : E → ℝ} {z : E} (hz : d z = 0) :
    quotient v d f z = D v f z := by simp [quotient,hz]

theorem quotient_rule (v : E) (d : E → ℝ) (hf : ContDiff ℝ ∞ f) (z : E) :
    d z * quotient v d f z = f z - f (z-d z • v) := by
  let x := fun r : ℝ => z + ((r-1)*d z) • v
  have hh (r : ℝ) : HasDerivAt x (d z • v) r := by
    simpa only [one_mul] using! ((((hasDerivAt_id' r).sub_const 1).mul_const (d z)).smul_const v).const_add z
  have h (r : ℝ) : HasDerivAt (f ∘ x) (d z * D v f (x r)) r := by
    simpa only [map_smul,smul_eq_mul,D] using
      ((diff hf (x r)).hasFDerivAt.comp_hasDerivAt r (hh r))
  have hc : Continuous fun r => d z * D v f (x r) :=
    continuous_const.mul ((smooth_D hf v).continuous.comp (continuous_iff_continuousAt.mpr
      fun r => (hh r).continuousAt))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => h r)
    (hc.intervalIntegrable 0 1)
  rw [intervalIntegral.integral_const_mul] at he
  simpa only [Function.comp_apply,show x 1 = z by simp [x],show x 0 = z-d z • v by
    simp [x,sub_eq_add_neg]] using! he


theorem D_line (hf : ContDiff ℝ ∞ f) (z v : E) :
    HasDerivAt (fun x : ℝ => f (z + x • v)) (D v f z) 0 := by
  simpa only [D,zero_smul,add_zero] using d_line (diff hf) z v 0

theorem D_shift {g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    {z w v u : E} (h : ∀ x : ℝ, f (z + x • v) = g (w + x • u)) :
    D v f z = D u g w := by
  have hd := D_line hf z v
  simp_rw [h] at hd
  exact hd.unique (D_line hg w u)

theorem D2_eq (h : ContDiff ℝ ∞ f) (u v z : E) :
    D u (D v f) z = second f z u v := by
  have he := d_field (h.of_le MetricHeat.two_le_smooth) z u v 0
  rw [zero_smul,add_zero] at he
  exact (D_line (smooth_D h v) z u).unique he
end
end HeatKernel.FirstFoot.Branches
