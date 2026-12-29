/-
Transfer the full torus theorem to all symmetric Riemannian realizations.
-/
import PolarHeat.HeatIsometry
import PolarHeat.AssertionIsometry
import PolarHeat.TorusTheorem

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,F) y)]

theorem ForHeat.transport {P : (ℝ → X → X → ℝ) → Prop} {Q : (ℝ → Y → Y → ℝ) → Prop}
    (hx : Symmetric E X) (hy : Symmetric F Y) (e : X ≃ᵢ Y)
    (hp : ∀ K, P K → Q (carry e K)) (h : ForHeat E X P) : ForHeat F Y Q := by
  haveI := hx.manifold
  haveI := hx.compact
  haveI := hx.connected
  haveI := hx.distance
  haveI := hx.tensor
  haveI := hy.manifold
  haveI := hy.compact
  haveI := hy.connected
  haveI := hy.distance
  haveI := hy.tensor
  letI := borel X
  letI := borel Y
  letI : BorelSpace X := ⟨rfl⟩
  letI : BorelSpace Y := ⟨rfl⟩
  obtain ⟨⟨μ,K,hk⟩,ha⟩ := h
  refine ⟨⟨_,_,hk.map F e⟩,?_⟩
  intro ν L hl
  have hc := hp (carry e.symm L) (ha _ _ (hl.map E e.symm))
  exact (congrArg Q (carry_symm (K := L) e.symm)).mp hc

/-- Theorem 1.3 for every smooth isometric realization and every classical heat kernel. -/
theorem torus_all (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] :
    TorusClaim E L := by
  obtain ⟨a,b,hx,h⟩ := Torus.quotient L
  refine ⟨⟨a,b,hx⟩,?_⟩
  intro F _ _ _ Y _ _ _ hy e
  exact ForHeat.transport hx hy e.symm
    (P := fun K => Assertions K (FlatList L))
    (Q := fun K => Assertions K (FlatList L)) (fun _ hk => hk.carry e.symm) h

end
end PolarHeat.Riemann
