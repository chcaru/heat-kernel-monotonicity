/-
Smoothness of averaged tensor fields, with the derivative bound uniform on compact sets.
-/
import ClassicalGroups.SegmentAverage
import Mathlib.Analysis.Calculus.ParametricIntegral

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]


open MeasureTheory

variable {G : Type} [TopologicalSpace G] [CompactSpace G]
  {a : G → E →L[ℝ] E} {b : G → V →L[ℝ] V} {f : E → V}

def transport (A : E →L[ℝ] E) (B : V →L[ℝ] V) :
    (E →L[ℝ] V) →L[ℝ] (E →L[ℝ] V) :=
  ((ContinuousLinearMap.compL ℝ E V V) B).comp ((ContinuousLinearMap.compL ℝ E E V).flip A)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [CompactSpace G] in
theorem transport_continuous (ha : Continuous a) (hb : Continuous b) :
    Continuous (fun g => transport (a g) (b g)) :=
  (((ContinuousLinearMap.compL ℝ E V V).continuous.comp hb).clm_comp
    ((ContinuousLinearMap.compL ℝ E E V).flip.continuous.comp ha))

variable [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasure μ]

def average (μ : Measure G) (a : G → E →L[ℝ] E) (b : G → V →L[ℝ] V) (f : E → V) (x : E) :=
  ∫ g, b g (f (a g x)) ∂μ

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem av_integrable (ha : Continuous a) (hb : Continuous b) (hf : Continuous f) (x : E) :
    Integrable (fun g => b g (f (a g x))) μ :=
  (hb.clm_apply (hf.comp (ha.clm_apply continuous_const))).integrable_of_hasCompactSupport
    (.of_compactSpace _)

omit [FiniteDimensional ℝ V] in
theorem av_derivative (ha : Continuous a) (hb : Continuous b) (hf : ContDiff ℝ ∞ f) (x : E) :
    HasFDerivAt (average μ a b f)
      (average μ a (fun g => transport (a g) (b g)) (fderiv ℝ f) x) x := by
  let c := fun g => transport (a g) (b g)
  have hc := transport_continuous ha hb
  have hd := (hf.fderiv_right (m := ∞) (by simp)).continuous
  have h : Continuous (fun z : E × G => c z.2 (fderiv ℝ f (a z.2 z.1))) :=
    (hc.comp continuous_snd).clm_apply (hd.comp ((ha.comp continuous_snd).clm_apply continuous_fst))
  obtain ⟨B,hB⟩ := ((isCompact_closedBall x 1).prod isCompact_univ).exists_bound_of_continuousOn h.continuousOn
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℝ)
    (F := fun y g => b g (f (a g y))) (F' := fun y g => c g (fderiv ℝ f (a g y)))
    (bound := fun _ => B) (Metric.closedBall_mem_nhds x zero_lt_one)
    (Eventually.of_forall fun y => (av_integrable μ ha hb hf.continuous y).1)
    (av_integrable μ ha hb hf.continuous x) (av_integrable μ ha hc hd x).1
    (ae_of_all _ fun g y hy => hB (y,g) ⟨hy,mem_univ _⟩) (integrable_const _)
    (ae_of_all _ fun g y _ => ?_)
  exact (b g).hasFDerivAt.comp y
    (((hf.differentiable (by simp)) (a g y)).hasFDerivAt.comp y (a g).hasFDerivAt)


omit [FiniteDimensional ℝ V] in
theorem average_smooth (ha : Continuous a) (hb : Continuous b) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (average μ a b f) := by
  rw [contDiff_infty]
  intro n
  induction n generalizing V with
  | zero =>
    simpa using (show Differentiable ℝ (average μ a b f) from
      fun x => (av_derivative μ ha hb hf x).differentiableAt).continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_fderiv]
    refine ⟨fun x => (av_derivative μ ha hb hf x).differentiableAt,by simp,?_⟩
    rw [show fderiv ℝ (average μ a b f) =
      average μ a (fun g => transport (a g) (b g)) (fderiv ℝ f) from
        funext fun x => (av_derivative μ ha hb hf x).fderiv]
    exact ih (transport_continuous ha hb) (hf.fderiv_right (by simp))
end
end HeatKernel.ClassicalGroups.Matching
