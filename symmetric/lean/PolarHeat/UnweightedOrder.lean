/-
Full irreducible order and a fixed late segment, read directly from the metric set of roots.
-/
import PolarHeat.ShapesOnAxes
import PolarHeat.CurvatureOrder

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (s : Symmetric E X) {x : X} {A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x}
    (q : CurvatureData E x A Q Λ)

attribute [local instance] tangentFinite

open Deck

include s

theorem Symmetric.shape_order (i : CoverCriterion.CompactIrreducible E X) (o : X) :
    ForSource E o (fun u =>
      ∀ (x : X) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
        (A : V →ₗᵢ[ℝ] TangentSpace 𝓘(ℝ,E) x), FlatAxes E x A →
      ∀ L : Submodule ℤ V, (∀ v, v ∈ L ↔ Endpoint E x (A v) x) →
      ∀ k : Dynkin.Shape (restrictedRoots E x A),
        let P := k.Listed L (Nat.card (FundamentalGroup X x))
        Affine.Classification E o u P ∧ (¬P → Affine.Fixed E o u)) := by
  obtain ⟨b,g⟩ := (s.curvature_order i o).2.2
  refine ⟨b,?_⟩
  intro μ u h t x V _ _ A hf L hl k
  obtain ⟨ι,_,P,Λ,q⟩ := s.on_axes hf
  have he : L = Λ := Submodule.ext fun v => (hl v).trans (q.periods v).symm
  subst L
  obtain ⟨c,hc⟩ := s.shape_read q i k
  dsimp only
  rw [← hc]
  exact (g μ u h t x A q).2 c

end
end PolarHeat.Riemann
