/-
Joint kernel continuity and termwise integration in the positive-time heat series.
-/
import PolarHeat.ModeProjection
import PolarHeat.ClassicalHeat

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {r s : ℝ}

attribute [local instance] Decomposition.normed Decomposition.inner Decomposition.fdim

namespace Decomposition
variable (D : Decomposition E μ)
open Module InnerProductSpace

variable {t : ℝ}

def heat (t : ℝ) (x y : X) := ∑' i, D.kernel i x y * Real.exp (-i.1*t)

include D in
theorem countable : Countable (Rate E X) := (D.count.increasing D.law).injective.countable

lemma heat_trace (ht : 0 < t) :
    Summable fun i => D.size i * Real.exp (-i.1*t) := by
  simpa using D.trace ht 0

omit [μ.IsOpenPosMeasure] in
lemma bound_term (x y : X) (i : Rate E X) :
    ‖D.kernel i x y * Real.exp (-i.1*t)‖ ≤ D.size i * Real.exp (-i.1*t) := by
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (D.kernel_bound i x y) (Real.exp_pos _).le

lemma heat_sum (ht : 0 < t) (x y : X) :
    HasSum (fun i => D.kernel i x y * Real.exp (-i.1*t)) (D.heat t x y) :=
  (Summable.of_norm_bounded (D.heat_trace ht) (D.bound_term x y)).hasSum

private lemma sum_continuous {α ι : Type} [TopologicalSpace α] {b : ι → ℝ}
    (F : ι → α → ℝ) (hc : ∀ i, Continuous (F i)) (hb : Summable b)
    (hm : ∀ i z, ‖F i z‖ ≤ b i) : Continuous (fun z => ∑' i, F i z) := by
  rw [← continuousOn_univ]
  exact continuousOn_tsum (f := F) (fun i => (hc i).continuousOn) hb (fun i z _ => hm i z)

lemma heat_continuous (ht : 0 < t) :
    Continuous (Function.uncurry (D.heat t)) := by
  let F (i : Rate E X) (z : X × X) := D.kernel i z.1 z.2 * Real.exp (-i.1*t)
  have hc (i) : Continuous (F i) := (D.joint i).mul continuous_const
  exact sum_continuous F hc (D.heat_trace ht) (fun i z => D.bound_term z.1 z.2 i)

theorem action_sum (f : C(X,ℝ)) (ht : 0 < t) (x : X) :
    HasSum (fun i => D.part i f x * Real.exp (-i.1*t)) (action μ D.heat f t x) := by
  haveI := D.countable
  let F (i : Rate E X) (y : X) := D.kernel i x y * Real.exp (-i.1*t) * f y
  let B (i : Rate E X) (_ : X) := D.size i * Real.exp (-i.1*t) * ‖f‖
  have hs := (D.heat_trace ht).mul_right ‖f‖
  have hi : Integrable (fun y => ∑' i, B i y) μ := integrable_const (∑' i, D.size i * Real.exp (-i.1*t) * ‖f‖)
  have hc (i) : Continuous (F i) :=
    ((D.kernel i x).continuous.mul continuous_const).mul f.continuous
  have hb (i) (y) : ‖F i y‖ ≤ B i y := by
    unfold F
    rw [norm_mul]
    exact mul_le_mul (D.bound_term (t := t) x y i) (f.norm_coe_le_norm y) (norm_nonneg _)
      ((norm_nonneg _).trans (D.bound_term (t := t) x y i))
  have h := hasSum_integral_of_dominated_convergence (F := F) (μ := μ)
    (f := fun y => D.heat t x y * f y) B (fun i => (hc i).aestronglyMeasurable)
    (fun i => Eventually.of_forall (hb i)) (Eventually.of_forall fun _ => hs)
    hi (Eventually.of_forall fun y => (D.heat_sum ht x y).mul_right (f y))
  rw [action,if_neg ht.ne']
  refine h.congr_fun fun i => ?_
  simp only [F,mul_right_comm (D.kernel i x _) (Real.exp _) _,integral_mul_const,D.part_eq]

end Decomposition

end
end PolarHeat.Riemann.Modes
