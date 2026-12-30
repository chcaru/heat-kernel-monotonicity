/-
Smooth the mass-weighted kernel via the graph estimate, then recover its normalization by integration.
-/
import PolarHeat.ParametrixResponse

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
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)

namespace Moving.Patch

variable {χ : E → ℝ} {S : Set E} {a : E} {y : X} {t : ℝ} {n m : ℕ}
    (b : Moving.Patch x G F Z r d χ S)

include k b

theorem weighted (hn : 2 * (m:ℝ) < -halfDim E + n)
    {M : E → ℝ} (hm : ∀ a ∈ S, 0 < M a ∧ Trial E (trial G F r χ n a)
      (force G F r χ n a) ∧
      Initial μ K (trial G F r χ n a) (fun t y => K t y (F a 0) * M a))
    (ht : 0 < t) :
    ContDiffOn ℝ m (fun a => M a • k.sectionAt t ((chartAt E x).symm a)) S := by
  have hu := Vary.smooth b.domain (fun _ ha z => b.trial_regular ha z n m t)
  have hd := Vary.smooth b.domain (fun _ ha (v : Slab t X) => b.slab_regular hn ha v)
  have he := (Response.graph k ht).smooth b.domain
    (fun a ha => b.relation k hn ht ha (hm a ha).2.1 (hm a ha).2.2) hd
  exact (hu.sub he).congr (fun _ _ => (sub_sub_cancel _ _).symm)

omit b [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem normalize {M : E → ℝ} (ht : 0 < t)
    (hw : ContDiffOn ℝ m (fun a => M a • k.sectionAt t ((chartAt E x).symm a)) S) :
    ContDiffOn ℝ m M S := by
  haveI := k.volume.1
  have hs := (ContinuousMap.toLp 2 μ ℝ).contDiff.comp_contDiffOn hw
  have he := hs.inner ℝ (contDiffOn_const (c := ContinuousMap.toLp 2 μ ℝ (1 : C(X,ℝ))))
  refine he.congr fun a _ => ?_
  rw [Function.comp_apply,HeatKernel.integral_inner]
  simp only [ContinuousMap.one_apply,ContinuousMap.smul_apply,smul_eq_mul,k.section_apply ht,
    mul_one,integral_const_mul,k.unit ht,mul_one]
end Moving.Patch
end
end PolarHeat.Riemann
