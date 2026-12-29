/-
Smooth symmetries and Riemannian probability volume for the intrinsic statements.
-/
import Mathlib.Geometry.Manifold.Riemannian.Basic
import PolarHeat.Segment

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]


/-- A geodesic symmetry is a smooth involutive isometry fixing the
given point, with negative identity as its differential there. -/
def AtPoint (x : X) (s : X ≃ᵢ X) : Prop :=
  s x = x ∧ Function.Involutive s ∧ ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ s ∧
  ∀ v : TangentSpace 𝓘(ℝ, E) x, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) s x v = -v

def GloballySymmetric (X : Type) [MetricSpace X] [ChartedSpace E X] : Prop :=
  ∀ x : X, ∃ s : X ≃ᵢ X, AtPoint E x s

variable [IsManifold 𝓘(ℝ, E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ, E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsContinuousRiemannianBundle E (fun x : X => TangentSpace 𝓘(ℝ, E) x)]
    [IsRiemannianManifold 𝓘(ℝ, E) X]

/-- Coordinate components of the metric with the vectors held constant
in the coordinates centered at the chart point. -/
def metric (x : X) (z u v : E) : ℝ :=
  let D := mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x).symm z
  ⟪D u,D v⟫

def gram (x : X) (z : E) :
    Matrix (Fin (Module.finrank ℝ E)) (Fin (Module.finrank ℝ E)) ℝ :=
  fun i j => metric E x z (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E j)

def density (x : X) (z : E) := Real.sqrt (gram E x z).det

/-- Every chart has the Riemannian density, with one global normalizing
factor. The reference Lebesgue measure on the model space may have
any fixed Haar normalization. -/
def ProbabilityVolume [MeasurableSpace X] (μ : Measure X) : Prop :=
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  IsProbabilityMeasure μ ∧ ∃ C > (0:ℝ), ∀ x : X, ∀ U : Set E, IsOpen U →
    U ⊆ (chartAt E x).target →
    μ ((chartAt E x).symm '' U) =
      ∫⁻ z in U, ENNReal.ofReal (C * density E x z) ∂(Measure.addHaar : Measure E)

end
end PolarHeat.Riemann
