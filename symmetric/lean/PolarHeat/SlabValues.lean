/-
Reconstruct the original trial and its forcing from time-independent data.
-/
import PolarHeat.FixedSlabData

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
open Metric
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

variable [FiniteDimensional ℝ E]
namespace Moving.Patch
variable {χ : E → ℝ} {S : Set E} {a : E} {y : X} {t : ℝ} {n m : ℕ}
    (b : Moving.Patch x G F Z r d χ S)
    (hn : 2 * (m:ℝ) < -halfDim E + n)
open Response
include b hn

theorem input_part (M : E → ℝ) (ht : t ∈ Set.Ioc (0:ℝ) 1) (ha : a ∈ S) :
    Response.part ht n (input G F r χ n M a) =
      (t^n * (M a)⁻¹) • Vary.pack (slab G F r χ n t) a := by
  ext y
  change t^n • ((M a)⁻¹ • Vary.pack (slab G F r χ n 1) a (Response.restrict ht y)) = _
  rw [ContinuousMap.smul_apply,Vary.pack_eq (fun z => b.slab_regular hn ha z),
    Vary.pack_eq (fun z => b.slab_regular hn ha z),smul_smul]
  rfl

theorem input_last (M : E → ℝ) (ht : t ∈ Set.Ioc (0:ℝ) 1) (ha : a ∈ S) :
    Response.last ht (input G F r χ n M a) =
      (t^n * (M a)⁻¹) • Vary.pack (fun p => trial G F r χ n p t) a := by
  ext y
  change (M a)⁻¹ • Vary.pack (bulk G F r χ n 1) a (endpoint ht y) = _
  rw [ContinuousMap.smul_apply,Vary.pack_eq (fun z => b.bulk_regular hn ha z),
    Vary.pack_eq (fun z => b.trial_regular ha z n m t)]
  change (M a)⁻¹ * (if 0 < t then t^n * trial G F r χ n a t y else 0) = _ * _
  rw [if_pos ht.1]
  ring

end Moving.Patch
end
end PolarHeat.Riemann
