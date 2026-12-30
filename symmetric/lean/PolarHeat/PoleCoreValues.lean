/-
Pull the two pole derivatives back to the normal coordinates of the fixed pole.
-/
import PolarHeat.PoleSupport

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

namespace Moving
variable {χ : E → ℝ} {S : Set E} {a : E} {y : X} {t : ℝ} {n m : ℕ}

namespace Patch

variable (b : Patch x G F Z r d χ S)
variable [FiniteDimensional ℝ E]
variable [IsManifold 𝓘(ℝ,E) ∞ X] {v : E}
open Pole
include b

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
lemma force_value (ha : a ∈ S) (hz : z ∈ core E r d) (ht : 0 < t) (n : ℕ) (v : E) :
    variation (force G F r χ n) a v t (F a z) =
    leader t z / t^2 * (shift Z v (rim Z G χ n) (t,a,chartAt E x (F a z)) +
      t^(n+1) * shift Z v (lastTerm Z G χ n) (t,a,chartAt E x (F a z))) := by
  obtain ⟨hy,he⟩ := b.core_near ha hz
  have h : (fun p => force G F r χ n p t (F a z)) =ᶠ[𝓝 a]
      fun p => defectTerm (G p) χ n t (Z (p,chartAt E x (F a z))) := by
    filter_upwards [b.domain.mem_nhds ha] with p hp using b.near hp hy _ t
  rw [variation,h.fderiv_eq,defect_deriv b.moving.log b.moving.tensor
    b.moving.normal b.cutoff.smooth _ _ _ ht,he]

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
lemma remainder_value (ha : a ∈ S) (hz : z ∈ core E r d) (t : ℝ) (n : ℕ) (v : E) :
    remainder Z x (trial G F r χ n) a v t (F a z) =
    leader t z * rate v (mainTerm Z G χ n) (t,a,chartAt E x (F a z)) := by
  obtain ⟨hy,he⟩ := b.core_near ha hz
  have h : (fun p => trial G F r χ n p t (F a z)) =ᶠ[𝓝 a]
      fun p => Geometry.cutoff (G p) χ n t (Z (p,chartAt E x (F a z))) := by
    filter_upwards [b.domain.mem_nhds ha] with p hp using b.near hp hy _ t
  rw [remainder,variation,h.fderiv_eq,trial,b.near ha hy,cutoff_deriv b.moving.log
    b.moving.tensor b.moving.normal b.cutoff.smooth,he]
end Patch
end Moving
end
end PolarHeat.Riemann
