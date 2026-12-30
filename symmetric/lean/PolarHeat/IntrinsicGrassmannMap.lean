/-
Construct the angular coordinates and prove the global metric comparison with the ordinary oriented Grassmannian.
-/
import PolarHeat.IntrinsicShortBasis
import PolarHeat.RealGrassmannPeriods
import PolarHeat.GrassmannIntrinsicDistance
import PolarHeat.ReparametrizeGrassmann
import PolarHeat.GeometricOrbit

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

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ)
    (e : q.J.E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) (q.expo 0))
    (he : ∀ w : q.J.E, mfderiv 𝓘(ℝ,q.J.E) 𝓘(ℝ,E) q.expo 0 w = e w)
include he

attribute [local instance] tangentFinite

open Real ClassicalType
variable {ρ : ℝ} {n : ℕ} {c : Fin (2+1) → V}

include R h
set_option maxHeartbeats 800000 in
theorem real_grassmann (a : Family ρ n 0 1 c Q) (hn : 0 < n) (hl : Λ = even c) :
    ∃ L : q.J.E ≃ₗ[ℝ] ThreePlane.Tangent n,
      ThreePlane.Describes (π^2 * ρ⁻¹) q.expo L ∧
      ∀ x, L (q.J.axis x) = ThreePlane.axes n (fun i => π * ClassicalType.entry ρ c x i) := by
  obtain ⟨⟨f,d⟩,ht⟩ := R.real_basis h q e he a hn
  let B := (e.toLinearIsometry.comp q.J.axis).equivRange
  have hg (x : V) :
      (R.pair h (q.expo 0)).point (B x) = (R.pair h (q.expo 0)).o ↔ x ∈ even c := by
    rw [← hl]
    exact (R.periods_agree h q e he x).symm
  have m := d.matched ht B (fun i => rfl) a.toChart hg
  have g := m.grassmann (R.orbit h (q.expo 0)) d.pos (d.coordinate_norm ht)
  exact ⟨_,g.precompose e (q := q.expo) (R.agree h q e he),d.angles ht B (fun i => rfl)⟩

end Reflections
end
end PolarHeat.Riemann
