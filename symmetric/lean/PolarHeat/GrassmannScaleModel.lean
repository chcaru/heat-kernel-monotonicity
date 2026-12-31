/-
Carrying the frame quotient along a similarity gives exactly the corresponding angular distance.
-/
import PolarHeat.GrassmannSimilarity

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

variable {U W : Type} [MetricSpace U] [MetricSpace W]
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {e : T ≃ₗ[ℝ] Tangent s} {p : T → U} {r : ℝ}
    {A B C : Frame s}

variable {P : Ordered s → U} {Q : Ordered s → W} {u : ℝ}

open Real

theorem Framed.scaled (a : Framed r P) {e : U ≃ₜ W} (hu : 0 < u)
    (b : Walk.Rescales e (√(r/u))) : Framed u (e ∘ P) where
  positive := hu
  onto := e.surjective.comp a.onto
  orbits A B := (e.injective.eq_iff).trans (a.orbits A B)
  sections := a.sections
  distance X Y := by
    rw [Function.comp_apply,Function.comp_apply,b.dist_eq]
    obtain ⟨⟨Z,hZ,d⟩,l⟩ := a.distance X Y
    refine ⟨⟨Z,hZ,by rw [length_scale a.positive hu,d]⟩,?_⟩
    rintro _ ⟨T,hT,rfl⟩
    rw [length_scale a.positive hu]
    exact mul_le_mul_of_nonneg_left (l ⟨T,hT,rfl⟩) (Real.sqrt_nonneg _)

end
end PolarHeat.ThreePlane
