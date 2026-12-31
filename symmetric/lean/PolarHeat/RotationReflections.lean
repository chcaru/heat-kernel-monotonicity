/-
A family of point reflections on the rotation group which sends antipodes to antipodes.
-/
import PolarHeat.ProjectivePeriod

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

open PDE ClassicalType
variable {n k : ℕ} {i j : Fin (n+1)}

open Riemann MeasureTheory
variable {X : Type} [MetricSpace X] [ChartedSpace (Alg (Row n 0)) X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,Alg (Row n 0)) x)]
    {a : X ≃ SO (Row n 0)}

open Harmonic.Alcove
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite
variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    {Y : Type} [MetricSpace Y] [ChartedSpace T Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)]
    {p : X → Y}

theorem Model.point_neg (m : Model a) :
    ∃ R : Reflections (Alg (Row n 0)) X,
      ∀ x y z, read a z = -read a y → read a (R.s x z) = -read a (R.s x y) := by
  haveI := m.compact
  haveI := m.manifold
  haveI := m.distance
  haveI := m.tensor
  obtain ⟨u,hu,hs,ho⟩ := Reflection.opposite_radius (E := Alg (Row n 0)) (X := X)
  choose s h g using m.at_point
  let R : Reflections (Alg (Row n 0)) X :=
    ⟨s,h,segments (Alg (Row n 0)),u,hu,hs,fun x => ⟨(s x).isometry,fun y => ho x y _ (h x)⟩⟩
  refine ⟨R,fun x y z e => ?_⟩
  change (a (s x z)).val = -(a (s x y)).val
  rw [g,g]
  change ((a x).val * ((a z)⁻¹).val) * (a x).val =
    -(((a x).val * ((a y)⁻¹).val) * (a x).val)
  rw [inv_val,inv_val,show (a z).val = -(a y).val from e,
    transpose_neg,Matrix.mul_neg,Matrix.neg_mul]

end
end PolarHeat.RotationGroup
