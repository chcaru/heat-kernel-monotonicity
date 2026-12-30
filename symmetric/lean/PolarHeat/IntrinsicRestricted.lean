/-
Construct the Riemannian restricted data for the same exponential, actual roots and period group as the transvection chart.
-/
import PolarHeat.IntrinsicRadialMetric
import PolarHeat.ManifoldList

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (x : X) (v : TangentSpace 𝓘(ℝ,E) x)

variable {F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x)}
    [FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x)]
    (hf : (R.pair h x).Flat F) [Fintype ((R.pair h x).Root F)]

def restricted : Restricted E X ((R.pair h x).roots hf) ((R.pair h x).periods hf) where
  simple := (R.pair h x).simple hf
  nonzero := (R.pair h x).roots_ne hf
  J := (R.pair h x).frame hf
  expo := R.Exp h x
  smooth := R.Exp_smooth h x
  initial := by
    have hi (y : X) (he : y = x) :
        ∃ A : TangentSpace 𝓘(ℝ,E) x ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) y, ∀ u, A u = u := by
      subst y
      exact ⟨LinearIsometryEquiv.refl ℝ _, fun _ => rfl⟩
    obtain ⟨A,hA⟩ := hi _ (R.Exp_zero h x)
    exact ⟨A,fun u => (R.initial h x u).trans (hA u).symm⟩
  rays := R.geodesic h x
  periods v := by
    change R.Exp h x v = R.Exp h x 0 ↔ _
    rw [R.Exp_zero h,← h.inj.eq_iff,R.Exp_image h]
    exact Iff.rfl
  jacobi := R.jacobi h x hf

end Reflections

end
end PolarHeat.Riemann
