/-
The Euclidean factor uses an actual smooth isometry onto the standard metric vector space with its tangent inner product.
-/
import PolarHeat.IsometryDifferential

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

namespace DeRham
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def Euclidean (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Type) [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (f : V ≃ᵢ X),
    ContMDiff 𝓘(ℝ,V) 𝓘(ℝ,E) ∞ f ∧ ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,V) ∞ f.symm ∧
      ∀ x, ∀ v w : TangentSpace 𝓘(ℝ,V) x,
        ⟪mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) f x v,mfderiv 𝓘(ℝ,V) 𝓘(ℝ,E) f x w⟫ = ⟪v,w⟫

theorem euclidean {a : V → X} (ha : Isometry a) (hb : Function.Surjective a) :
    Euclidean E X := by
  let f : V ≃ᵢ X := ⟨Equiv.ofBijective a ⟨ha.injective,hb⟩,ha⟩
  exact ⟨V,inferInstance,inferInstance,inferInstance,f,isometry_smooth f,isometry_smooth f.symm,
    Change.differential V E f⟩

end DeRham

end
end PolarHeat.Riemann
