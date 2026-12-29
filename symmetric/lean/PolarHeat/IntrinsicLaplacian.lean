/-
The Laplace–Beltrami operator on a smooth manifold in an orthonormal tangent frame.
-/
import PolarHeat.IntrinsicVolume
import PolarHeat.FacetHessian

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

local instance tangentFinite (x : X) : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, E) x) := by
  change FiniteDimensional ℝ E
  infer_instance

/-- Coordinates of a unit tangent frame at the point. -/
def frame (x : X) (i : Fin (Module.finrank ℝ (TangentSpace 𝓘(ℝ, E) x))) : E :=
  mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E x) x (stdOrthonormalBasis ℝ (TangentSpace 𝓘(ℝ, E) x) i)

/-- The inner product of Γ(v,v) with w, via the Koszul formula for
constant coordinate fields v and w. -/
def connection (x : X) (v w : E) : ℝ :=
  let z := chartAt E x x
  fderiv ℝ (fun y => metric E x y v w) z v -
    fderiv ℝ (fun y => metric E x y v v) z w / 2

def inChart (f : X → ℝ) (x : X) (z : E) := f ((chartAt E x).symm z)

def Twice (f : X → ℝ) : Prop :=
  ∀ x, ContDiffAt ℝ 2 (inChart E f x) (chartAt E x x)

/-- Trace of the covariant Hessian. With this sign a positive-frequency
Euclidean plane wave has a negative eigenvalue. -/
def laplacian (f : X → ℝ) (x : X) : ℝ :=
  let z := chartAt E x x
  let u := inChart E f x
  let v := frame E x
  ∑ i, (second u z (v i) (v i) -
    ∑ j, connection E x (v i) (v j) * fderiv ℝ u z (v j))

end
end PolarHeat.Riemann
