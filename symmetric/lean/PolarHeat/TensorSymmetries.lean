/-
The tensor formulation assumes a global Riemannian diffeomorphism with negative differential at each prescribed fixed point.
-/
import PolarHeat.TensorDiffeomorphism
import PolarHeat.InvolutiveIsometry
import PolarHeat.IsometryDifferential

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace TensorIsometry

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [H : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [CompactSpace X] [ConnectedSpace X]

def Symmetries (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (X : Type) [TopologicalSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)] :=
  ∀ x : X, ∃ f : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) X X ∞, f x = x ∧
    (∀ y, ∀ v w : TangentSpace 𝓘(ℝ,E) y,
      ⟪mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f y v,mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f y w⟫ = ⟪v,w⟫) ∧
    ∀ v : TangentSpace 𝓘(ℝ,E) x, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) f x v = -v

theorem iff_symmetric : Symmetries E X ↔ Symmetric E X := by
  constructor
  · intro r
    refine IsolatedSymmetry.criterion.mpr (fun x => ?_)
    obtain ⟨f,hx,hg,hd⟩ := r x
    let e : X ≃ᵢ X := ⟨f.toEquiv,metric f hg⟩
    exact ⟨e,IsolatedSymmetry.point.mp ⟨hx,IsolatedSymmetry.involutive (e:=e) (E:=E)
      (p:=x) hx hd,f.contMDiff,hd⟩⟩
  intro s x
  obtain ⟨e,h⟩ := s.symmetries x
  let f : Diffeomorph 𝓘(ℝ,E) 𝓘(ℝ,E) X X ∞ :=
    ⟨e.toEquiv,isometry_smooth e,isometry_smooth e.symm⟩
  exact ⟨f,h.1,Change.differential E E e,h.2.2.2⟩

end TensorIsometry

end
end PolarHeat.Riemann
