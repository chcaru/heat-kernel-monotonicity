/-
The integral rotations have exactly two cosets modulo the even lattice.
-/
import PolarHeat.SpinCoordinates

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
variable {X : Type} [MetricSpace X] [ChartedSpace (Alg (Row n k)) X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,Alg (Row n k)) x)]
    {a : X ≃ SO (Row n k)}

open Deck
variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T]
    {Y : Type} [MetricSpace Y] [ChartedSpace T Y]
    [RiemannianBundle (fun y : Y => TangentSpace 𝓘(ℝ,T) y)]
    {p : Y → X}

def reps (n : ℕ) (b : Bool) : W n := if b then steps n 0 else 0

lemma spin_index (n : ℕ) : Transversal (cube (steps n)) (even (steps n)) (reps n) := by
  have h := (steps_chart n).unit_out 0
  refine ⟨even_le _,?_,?_,?_⟩
  · intro b
    cases b
    · exact Submodule.zero_mem _
    exact unit_mem _ _
  · intro z hz
    rw [cube_eq _ 0] at hz
    rcases parity (double_mem _ _) hz with t|t
    · exact ⟨false,by simpa [reps]⟩
    exact ⟨true,t⟩
  intro a b e
  cases a <;> cases b <;> simp [reps,h] at e ⊢

end
end PolarHeat.RotationGroup
