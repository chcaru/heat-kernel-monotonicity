/-
Riemannian coverings by the pullback identity, permitting a different model vector space upstairs.
-/
import PolarHeat.CoverLocalDiffeomorphism
import PolarHeat.TangentLocalDiffeo

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
  {Y : Type} [MetricSpace Y] [ChartedSpace E Y]
  [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,E) y)]
  {p : Y → X}

def RiemannianCover (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)] (p : Y → X) : Prop :=
  Function.Surjective p ∧ IsCoveringMap p ∧ IsLocalDiffeomorph 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ p ∧
    ∀ y, ∀ v w : TangentSpace 𝓘(ℝ,F) y,
      ⟪mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) p y v,mfderiv 𝓘(ℝ,F) 𝓘(ℝ,E) p y w⟫ = ⟪v,w⟫

theorem SmoothCover.riemannian (h : SmoothCover E p) : RiemannianCover E E p := by
  refine ⟨h.metric.1,h.metric.2.1,h.local_diffeomorphism,?_⟩
  intro y v w
  have a := h.tangent.speed y (v+w)
  rw [map_add] at a
  have b := congrArg (·^2) a
  simp only [norm_add_sq_real,h.tangent.speed] at b
  linarith

end
end PolarHeat.Riemann
