/-
The normalized volume, heat law and vanishing tails give uniform one-step error for distance Gaussians.
-/
import PolarHeat.HomogeneousControl

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)

open Real Bridge
namespace HeatKernel
include k

lemma walk_semigroup : Walk.Kernel μ K :=
  ⟨fun _ ht => k.positive ht,k.continuous,fun _ ht => k.unit ht,fun _ ht _ hu => k.law ht hu⟩

lemma walk_tail : Walk.Tail K := by
  intro δ hd ε he
  have he' := half_pos (sq_pos_of_pos hd)
  filter_upwards [self_mem_nhdsWithin,k.global_upper _ he',
    (Bridge.exponential_decay he').eventually (gt_mem_nhds he)] with h hh hu hf p y hy
  change 0 < h at hh
  apply le_trans ((le_abs_self _).trans (hu _ _))
  apply le_trans _ hf.le
  rw [Real.exp_le_exp,div_le_div_iff_of_pos_right (by positivity)]
  linarith [(sq_le_sq₀ hd.le dist_nonneg).mpr hy]

variable (h : ∀ x y : X, ∃ e : X ≃ᵢ X, e x = y)
include h

lemma uniform_measure : Walk.Uniform μ := by
  intro t _ p y
  obtain ⟨e,rfl⟩ := h p y
  haveI : Nonempty X := ⟨p⟩
  have he : MeasurePreserving e μ μ := ⟨e.continuous.measurable,(k.invariant E e k).1⟩
  rw [Walk.volumeAt,Walk.volumeAt,← he.integral_comp
    e.toHomeomorph.toMeasurableEquiv.measurableEmbedding (Walk.bump t (e p))]
  simp only [Walk.bump,e.dist_eq]

theorem walk_error : ∃ C, Walk.Error μ K C := by
  haveI := k.volume.1
  haveI := k.support
  obtain ⟨A,C,hC,hc⟩ := k.homogeneous_control h
  exact ⟨_,hc.error k.walk_semigroup hC (k.uniform_measure h) k.walk_tail⟩

end HeatKernel

end
end PolarHeat.Riemann
