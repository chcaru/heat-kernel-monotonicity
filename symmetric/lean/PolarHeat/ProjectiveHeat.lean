/-
PSO(8) is positive. Starting with PSO(10) the fixed rise and finite-time obstruction hold.
-/
import PolarHeat.ProjectiveRotations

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

theorem Model.projective_heat (m : Model a) (hn : 3 ≤ n) (u : Riemann.Symmetric T Y)
    (c : Projective a p) [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} {K : ℝ → Y → Y → ℝ} (h : HeatKernel T μ K) :
    Equivalent K (n = 3) ∧ (n ≠ 3 → {t | Good K t}.Finite ∧ FixedRise K) := by
  obtain ⟨q⟩ := m.projective_chart hn u c
  have he : half (steps n) ≠ cube (steps n) := fun e => (steps_chart n).half_out e.le
  have g := q.signed_classification u h (family 0 hn)
  simpa only [listed_iff 0 hn,he,or_false,eq_self,and_true,ne_eq] using g

end
end PolarHeat.RotationGroup
