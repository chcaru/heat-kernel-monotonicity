/-
Public targets of the manifold project. These are propositions to prove. The finite-exception implication is checked here.
-/
import PolarHeat.ManifoldList
import PolarHeat.PaperQuantifiers
import PolarHeat.HeatIdentify

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]

open PDE
variable (X : Type) [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

/-- Require existence as well as the stated assertion for every
solution kernel. Use the Borel sets of the given metric. -/
def ForHeat (P : (ℝ → X → X → ℝ) → Prop) : Prop :=
  letI : MeasurableSpace X := borel X
  (∃ (μ : Measure X) (K : ℝ → X → X → ℝ), HeatKernel E μ K) ∧
    ∀ (μ : Measure X) (K : ℝ → X → X → ℝ), HeatKernel E μ K → P K

/-- Theorem 1.1. -/
def GlobalClaim : Prop := Symmetric E X → ForHeat E X (fun K => Equivalent K (Listed X))

/-- Theorem 12.1. -/
def FiniteClaim : Prop :=
  Symmetric E X → ForHeat E X (fun K => ¬Listed X → {t | Good K t}.Finite)

theorem GlobalClaim.finite (h : GlobalClaim E X) : FiniteClaim E X := by
  intro s
  obtain ⟨he,hk⟩ := h s
  exact ⟨he,fun μ K k => (hk μ K k).finite⟩

/-- Existence of a restricted root system with a Cartan table entry. -/
def HasCoordinates : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (ι : Type) (_ : Fintype ι) (R : ι → Factor V)
    (L : Submodule ℤ V), Nonempty (Restricted E X R L) ∧ Nonempty (Cartan R)

/-- Theorem 1.2. Every choice of restricted root coordinates has to
give the same classification. The fixed geodesic is asserted only
for an excluded irreducible compact form. -/
def IrreducibleClaim : Prop :=
  Symmetric E X → Irreducible X → HasCoordinates E X ∧
  ForHeat E X (fun K =>
    ∀ {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
      {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V},
      Restricted E X R L → ∀ c : Cartan R, Equivalent K (c.Listed L) ∧
        (¬c.Listed L → {t | Good K t}.Finite ∧ FixedRise K))

/-- Theorem 1.3. The quotient must admit a smooth symmetric realization,
and the conclusion applies to every isometric smooth symmetric realization. -/
def TorusClaim (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L] : Prop :=
  (∃ (_ : ChartedSpace E (Flat L))
    (_ : RiemannianBundle (fun x : Flat L => TangentSpace 𝓘(ℝ, E) x)),
    Symmetric E (Flat L)) ∧
  ∀ {F : Type} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {Y : Type} [MetricSpace Y] [ChartedSpace F Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, F) y)],
    Symmetric F Y → (Y ≃ᵢ Flat L) →
    ForHeat F Y (fun K => Equivalent K (FlatList L) ∧
      (¬FlatList L → {t | Good K t}.Finite ∧ FixedRise K))

end
end PolarHeat.Riemann
