/-
The list in Theorem 1.1, with the curved table stated in terms of the differential of the exponential.
-/
import PolarHeat.SymmetricManifold
import PolarHeat.SpaceList

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {ι : Type} [Fintype ι]

/-- Recover the table entries from the Riemannian exponential.
The initial differential identifies the full tangent space. The
maximal flat and root spaces are the simultaneous directions with
Jacobi factors 1 and sinc(π α(v)), with dimensions given by R.
No heat data or classification conclusion enters this definition. -/
structure Restricted (X : Type) [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    (R : ι → Factor V) (L : Submodule ℤ V) where
  simple : PDE.Simple R
  nonzero : ∀ i, (R i).a ≠ 0
  J : JacobiFrame R
  expo : J.E → X
  smooth : ContMDiff 𝓘(ℝ, J.E) 𝓘(ℝ, E) ∞ expo
  initial : ∃ A : J.E ≃ₗᵢ[ℝ] TangentSpace 𝓘(ℝ, E) (expo 0),
    ∀ w : J.E, mfderiv 𝓘(ℝ, J.E) 𝓘(ℝ, E) expo 0 w = A w
  rays : ∀ w : J.E, Geodesic ‖w‖ (fun t => expo (t • w))
  periods : ∀ v, expo (J.axis v) = expo 0 ↔ v ∈ L
  jacobi : ∀ v : V, ∀ w : J.E,
    ‖mfderiv 𝓘(ℝ, J.E) 𝓘(ℝ, E) expo (J.axis v) w‖^2 = J.form v w

def InTable (X : Type) [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)] : Prop :=
  ∃ (V : Type) (_ : NormedAddCommGroup V) (_ : InnerProductSpace ℝ V)
    (_ : FiniteDimensional ℝ V) (ι : Type) (_ : Fintype ι)
    (R : ι → Factor V) (L : Submodule ℤ V) (_ : Restricted E X R L) (c : Cartan R),
    c.Listed L

def TableFactor (Y : Type) [MetricSpace Y] : Prop :=
  Irreducible Y ∧
  ∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℝ F)
    (_ : FiniteDimensional ℝ F) (_ : ChartedSpace F Y)
    (_ : RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ, F) y)),
    Symmetric F Y ∧ InTable F Y

def Listed (X : Type) [MetricSpace X] : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (Y : ι → Type) (_ : ∀ i, MetricSpace (Y i))
    (_ : MetricProduct X Y), ∀ i, FlatPiece (Y i) ∨ Round.Joint (Y i) ∨ TableFactor (Y i)

end
end PolarHeat.Riemann
