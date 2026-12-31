/-
Identify the signed systems and the common even coordinate lattice on the universal covers of SO.
-/
import PolarHeat.RotationClassification
import PolarHeat.AllUniversalCharts
import PolarHeat.SignedFullSpan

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

lemma spin_periods [Subsingleton (Fin k)] (hn : 3 ≤ n) :
    corootSpan (factors n k) = even (steps n) := by
  simpa [ClassicalType.base] using (family k hn).lattice (simple n k)

theorem Model.spin_exists [Subsingleton (Fin k)] (m : Model a) (hn : 3 ≤ n) :
    ∃ (Z : Type) (_ : MetricSpace Z) (_ : ChartedSpace (Alg (Row n k)) Z)
      (_ : RiemannianBundle (fun z : Z => TangentSpace 𝓘(ℝ,Alg (Row n k)) z)) (r : Z → X),
      Riemann.Symmetric (Alg (Row n k)) Z ∧ SmoothCover (Alg (Row n k)) r ∧
        SimplyConnectedSpace Z := by
  obtain ⟨Z,_,_,_,r,s,c,g,-⟩ := m.chart.universal m.symmetric ((family k hn).full_span (simple n k))
  exact ⟨Z,_,_,_,r,s,c,g⟩

theorem Model.spin [Subsingleton (Fin k)] (m : Model a) (hn : 3 ≤ n)
    (u : Riemann.Symmetric T Y) [SimplyConnectedSpace Y] (c : LocalCover p) :
    Nonempty (Restricted T Y (factors n k) (even (steps n))) := by
  rw [← spin_periods (k := k) hn]
  exact m.chart.universal_chart m.symmetric u ((family k hn).full_span (simple n k)) c

end
end PolarHeat.RotationGroup
