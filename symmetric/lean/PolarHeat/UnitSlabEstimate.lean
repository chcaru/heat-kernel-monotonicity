/-
On each open patch, all the time-weighted derivatives are bounded by the same fixed smooth map.
-/
import PolarHeat.SlabValues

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

open Response
variable {M : E → ℝ} (hn : 2 * (m:ℝ) < -halfDim E + n)
    (hm : ∀ a ∈ S,0 < M a ∧ Trial E (trial G F r χ n a)
      (force G F r χ n a) ∧
      Initial μ K (trial G F r χ n a) (fun t y => K t y (F a 0) * M a))

include b k hn hm

theorem input_relation (ht : t ∈ Set.Ioc (0:ℝ) 1) (ha : a ∈ S) :
    Response.Rel E t μ K (Response.part ht n (input G F r χ n M a))
      (Response.last ht (input G F r χ n M a) -
        t^n • k.sectionAt t ((chartAt E x).symm a)) := by
  have hr := b.relation k hn ht.1 ha (hm _ ha).2.1 (hm _ ha).2.2
  have hu := (Response.graph k ht.1).scale hr (t^n * (M a)⁻¹)
  rw [smul_sub,smul_smul,mul_assoc,inv_mul_cancel₀ (hm _ ha).1.ne',mul_one] at hu
  rw [b.input_part hn M ht ha,b.input_last hn M ht ha]
  exact hu

theorem slab_estimate (ht : t ∈ Set.Ioc (0:ℝ) 1) (ha : a ∈ S) :
    ‖iteratedFDeriv ℝ m (fun u => t^n • k.sectionAt t ((chartAt E x).symm u)) a‖ ≤
      2 * ‖iteratedFDeriv ℝ m (input G F r χ n M) a‖ :=
  (graph_on_unit k ht n).jets b.domain
    (fun _ hu => b.input_relation k hn hm ht hu) (b.smooth_input k hn hm) ha

end Moving.Patch
end
end PolarHeat.Riemann
