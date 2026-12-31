/-
Intrinsic specification of a root rotation by its action on the initial velocity and along a geodesic.
-/
import PolarHeat.IsometricFlow
import PolarHeat.TravelTransvections

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

open Real

/-- The two velocities of a root turn. The moving frame is given by
transvections along the ray. Both derivatives are in the manifold. -/
structure RotationField (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X] (σ : X → X ≃ᵢ X) (o : X)
    (c : ℝ → X) (v z : TangentSpace 𝓘(ℝ,E) o) (a : ℝ) (g : ℝ → X ≃ᵢ X) : Prop where
  initial : HasDerivAt (fun t => (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (g t) o v :
    TangentSpace 𝓘(ℝ,E) o)) (a • z) 0
  along : ∃ T : ℝ → X ≃ᵢ X, IsometricFlow E T ∧ (∀ s, T s ∈ transvections σ) ∧
    (∀ s, T s o = c s) ∧ ∀ s,
      mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun t => g t (c s)) 0 1 =
        sin (s*a) • mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (T s) o z

variable {σ : X → X ≃ᵢ X} {o : X} {c : ℝ → X}
    {v z : TangentSpace 𝓘(ℝ,E) o} {a : ℝ} {g : ℝ → X ≃ᵢ X}

omit [FiniteDimensional ℝ E] in
lemma RotationField.sign (h : RotationField E σ o c v (-z) (-a) g) :
    RotationField E σ o c v z a g := by
  obtain ⟨T,hT,hg,ho,hs⟩ := h.along
  refine ⟨by simpa only [neg_smul,smul_neg,neg_neg] using h.initial,T,hT,hg,ho,fun s => ?_⟩
  have u := hs s
  rw [mul_neg,sin_neg,map_neg,neg_smul,smul_neg,neg_neg] at u
  exact u

end
end PolarHeat.Riemann
