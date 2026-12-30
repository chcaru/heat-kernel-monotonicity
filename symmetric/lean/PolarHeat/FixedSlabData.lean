/-
Normalize the trial and forcing simultaneously on the unit slab. No data on this slab depend on the evaluation time.
-/
import PolarHeat.SlabRestriction
import PolarHeat.WeightedTrialSlab
import PolarHeat.SectionSmoothing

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

def input (G : E → E → Form E) (F : E → E → X) (r : ℝ) (χ : E → ℝ) (n : ℕ)
    (M : E → ℝ) (a : E) : Response.Pair X :=
  (M a)⁻¹ • (Vary.pack (bulk G F r χ n 1) a,Vary.pack (slab G F r χ n 1) a)

include k b hn hm in
theorem smooth_input :
    ContDiffOn ℝ m (input G F r χ n M) S := by
  have hu := Vary.smooth b.domain (fun _ ha (z : Slab 1 X) => b.bulk_regular hn ha z)
  have hd := Vary.smooth b.domain (fun _ ha (z : Slab 1 X) => b.slab_regular hn ha z)
  have hc := normalize k one_pos (b.weighted k hn hm one_pos)
  exact (hc.inv (fun a ha => (hm a ha).1.ne')).smul (hu.prodMk hd)

omit [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] [BorelSpace X] in
include k in
theorem graph_on_unit (ht : t ∈ Set.Ioc (0:ℝ) 1) (n : ℕ) :
    BoundedGraph (fun u w =>
      Response.Rel E t μ K (Response.part ht n u) (last ht u - w)) 2 :=
  (Response.graph k ht.1).transfer _ _ (part_bound ht n) (last_bound ht) ht.2

end Moving.Patch
end
end PolarHeat.Riemann
