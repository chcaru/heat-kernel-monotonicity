/-
The manifold velocity along an isometry flow in the finite-dimensional embedding.
-/
import PolarHeat.EmbeddingTangent

open Filter Manifold
open scoped RealInnerProductSpace Topology Manifold ContDiff

namespace PolarHeat.Representation.Full
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type} [MetricSpace X] {b : X → H}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (h : Full E b)

open Riemann

open MatrixFlow
variable [FiniteDimensional ℝ H] [CompactSpace X] {A : H →L[ℝ] H}

include h in
theorem orbit_velocity (ha : A ∈ h.algebra) (x : X) :
    D (E := E) (b := b) x (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E)
      (fun t => h.move (flow A t) x) 0 1) = A (b x) := by
  let c := fun t => h.move (flow A t) x
  have h₀ : c 0 = x := by simp [c,h.move_one]
  have he := mfderiv_comp (0:ℝ) ((h.smooth (c 0)).mdifferentiableAt (by simp))
    (show MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0 from
      ((h.orbit_smooth ha x) 0).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv,h₀] at he
  have hd : HasDerivAt (b ∘ c) (A (b x)) 0 := by
    simp only [Function.comp_def,c,h.move_apply (h.member ha _)]
    simpa using (init A).clm_apply (hasDerivAt_const (0:ℝ) (b x))
  have e := hd.deriv
  rw [← fderiv_apply_one_eq_deriv,he] at e
  exact e

end
end PolarHeat.Representation.Full
