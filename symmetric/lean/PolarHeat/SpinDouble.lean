/-
The universal Riemannian cover of each matrix group here has exactly two sheets over every rotation.
-/
import PolarHeat.SpinIndex
import PolarHeat.UniversalSheets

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

attribute [local instance] JacobiFrame.normed

theorem Model.spin_double [Subsingleton (Fin k)] (m : Model a) (hn : 3 ≤ n)
    [SimplyConnectedSpace Y] (c : LocalCover p) (x : X) : Nonempty (Bool ≃ {y // p y = x}) := by
  have tr : Transversal (cube (steps n)) (corootSpan (factors n k)) (reps n) := by
    rw [spin_periods hn]
    exact spin_index _
  obtain ⟨e⟩ := m.chart.sheets m.symmetric tr c
  haveI := m.connected
  haveI := ChartedSpace.locallyPathConnectedSpace (Alg (Row n k)) X
  haveI : PathConnectedSpace X := pathConnectedSpace_iff_connectedSpace.mpr inferInstance
  obtain ⟨γ⟩ := PathConnectedSpace.joined (m.chart.expo 0) x
  exact ⟨e.trans (Equiv.ofBijective _ (c.2.1.monodromy_bijective (.mk γ)))⟩

end
end PolarHeat.RotationGroup
