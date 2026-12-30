/-
Arbitrary regularity of the compact heat kernel as a map of its pole into the uniform norm.
-/
import PolarHeat.MassRegularity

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

theorem smooth_section (ht : 0 < t) :
    ContDiffOn ℝ ∞ (k.sectionAt t ∘ (chartAt E x).symm) S := by
  apply contDiffOn_infty.mpr
  intro m
  obtain ⟨n,hn⟩ := exists_nat_gt (halfDim E + 2*(m:ℝ))
  have hn' : halfDim E < n := by linarith [Nat.cast_nonneg (α := ℝ) m]
  obtain ⟨M,hM⟩ := b.mass k hn'
  have hw := b.weighted k (n := n+1) (m := m) (by push_cast;linarith) hM ht
  have hc := normalize k ht hw
  refine ((hc.inv (fun a ha => (hM a ha).1.ne')).smul hw).congr ?_
  intro a ha
  exact (inv_smul_smul₀ (hM a ha).1.ne' _).symm
end Moving.Patch
end
end PolarHeat.Riemann
