/-
Metric trace in smooth regular parameters agrees with the intrinsic Laplacian.
-/
import PolarHeat.ParameterMetric
import PolarHeat.LaplacianTrace
import PolarHeat.SmoothContraction
import PolarHeat.RiemannNormal

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {φ : T → X} {a : T} {x : X}

open Geometry Metric

namespace Parameters

variable (s : ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,E) ∞ φ)

variable (E) in
def Regular (φ : T → X) (a : T) : Prop :=
  (fderiv ℝ (localMap E φ (φ a)) a).IsInvertible

variable {g : T → Form T}

include s
omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ T]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma Regular.onto (hi : Regular E φ a) :
    Function.Surjective (mfderiv 𝓘(ℝ,T) 𝓘(ℝ,E) φ a) := by
  intro v
  obtain ⟨w,hw⟩ := (show (fderiv ℝ (localMap E φ (φ a)) a).IsInvertible from hi).surjective v
  exact ⟨w,(differential s a w).symm.trans hw⟩

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ T]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
lemma Regular.positive (hi : Regular E φ a) : Positive (induced E φ a) := by
  have hp := induced_local s (mem_chart_source E (φ a))
  have hh := positive_chart ((chartAt E (φ a)).map_source (mem_chart_source _ _))
  unfold Regular at hi
  refine ⟨fun u v => ?_,fun v hv => ?_⟩
  · rw [← hp,← hp]
    exact hh.symm _ _
  rw [← hp]
  exact hh.pos _ (fun he => hv (hi.injective (he.trans (map_zero _).symm)))

omit [FiniteDimensional ℝ T] in
lemma Regular.pull (hi : Regular E φ a) (hh : ContDiffAt ℝ ∞ g a)
    (he : g =ᶠ[𝓝 a] induced E φ) :
    Pull g (chartForm (φ a)) (localMap E φ (φ a)) a := by
  have hx := mem_chart_source E (φ a)
  unfold Regular at hi
  refine ⟨hh.differentiableAt (by simp),tensor_at E _,
    (smooth s hx).of_le (by decide),hi.surjective,positive_chart ((chartAt E _).map_source hx),?_⟩
  filter_upwards [he,(s a).continuousAt.eventually ((chartAt E _).open_source.mem_nhds hx)]
    with y hy hy' u v
  rw [hy]
  exact induced_local s hy' u v

lemma Regular.trace (hi : Regular E φ a) (hh : ContDiffAt ℝ ∞ g a)
    (he : g =ᶠ[𝓝 a] induced E φ) {f : X → ℝ}
    (hf : ContDiffAt ℝ 2 (inChart E f (φ a)) (chartAt E (φ a) (φ a))) :
    laplacian E f (φ a) = delta g (f ∘ φ) a := by
  have r := hi.pull s hh he
  have hp := hi.positive s
  rw [← he.self_of_nhds] at hp
  let D := fderiv ℝ (localMap E φ (φ a)) a
  have hid : D.IsInvertible := hi
  have hb := frame_resolves E (φ a)
  have ha : Resolves (g a) (D.inverse ∘ frame E (φ a)) := by
    apply hb.comp
    · exact hid.inverse.surjective
    intro v w
    rw [← r.metric.self_of_nhds]
    have hr (z) : D (D.inverse z) = z := DFunLike.congr_fun hid.self_comp_inverse z
    rw [hr,hr]
    rfl
  have hc : (f ∘ φ) =ᶠ[𝓝 a] (inChart E f (φ a)) ∘ localMap E φ (φ a) := by
    filter_upwards [(s a).continuousAt.eventually ((chartAt E _).open_source.mem_nhds
      (mem_chart_source E (φ a)))] with y hy using congrArg f ((chartAt E (φ a)).left_inv hy).symm
  rw [delta_congr g hc,ha.delta hp,trace_at]
  exact (r.trace ha hb hf).symm
end Parameters
end
end PolarHeat.Riemann
