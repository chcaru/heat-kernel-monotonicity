/-
The nontrivial coweight of SO in even dimension exponentiates to minus the identity.
-/
import PolarHeat.SpinForms
import PolarHeat.SignedLattices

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

lemma projective_weight (m : Model a) (hn : 3 ≤ n) :
    coweights (factors n 0) = half (steps n) := by
  obtain ⟨u,hu⟩ := (m.chart.chambers m.symmetric).regular
  simpa using ((family 0 hn).lattices hu.toArrangement).2

lemma half_angle (n : ℕ) (i) : angle (halfSum (steps n)) i = Real.pi := by
  rw [← angle_eq]
  change 2*Real.pi * ClassicalType.entry _ _ _ _ = _
  rw [(steps_chart n).at_halfSum]
  ring

lemma half_exp (n : ℕ) : exp (toral n 0 (halfSum (steps n))).val = -1 := by
  simpa using! block_scalar (k := 0) (halfSum (steps n)) (-1)
    (fun i => by simp [half_angle]) Fin.elim0

lemma half_mem (n : ℕ) : halfSum (steps n) ∈ half (steps n) :=
  Submodule.mem_sup_right (Submodule.subset_span rfl)

end
end PolarHeat.RotationGroup
