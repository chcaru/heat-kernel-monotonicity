/-
The universal covers are positive exactly at Spin(8) in ranks at least four. The excluded cases have a fixed rising geodesic.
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

lemma spin_list (k : ℕ) (hn : 3 ≤ n) :
    ClassicalType.Listed (steps n) (2*k) 0 (even (steps n)) ↔ n = 3 ∧ k = 0 := by
  have h : even (steps n) ≠ cube (steps n) := by
    intro e
    apply (steps_chart n).unit_out 0
    rw [e]
    exact Submodule.subset_span (Set.mem_range_self _)
  have h₁ : n ≠ 1 := by omega
  simp [ClassicalType.Listed,h,h₁]

theorem Model.spin_heat [Subsingleton (Fin k)] (m : Model a) (hn : 3 ≤ n)
    (u : Riemann.Symmetric T Y) [SimplyConnectedSpace Y] (c : LocalCover p)
    [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} {K : ℝ → Y → Y → ℝ}
    (d : HeatKernel T μ K) :
    Equivalent K (n = 3 ∧ k = 0) ∧
      (¬(n = 3 ∧ k = 0) → {t | Good K t}.Finite ∧ FixedRise K) := by
  obtain ⟨q⟩ := m.spin hn u c
  rw [← spin_list k hn]
  exact q.signed_classification u d (family k hn)

end
end PolarHeat.RotationGroup
