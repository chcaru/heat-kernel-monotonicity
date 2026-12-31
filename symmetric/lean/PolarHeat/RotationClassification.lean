/-
The positive SO form in signed coordinates, obtained from the special orthogonal matrices.
-/
import PolarHeat.RotationFamily
import PolarHeat.RotationCompleteness
import PolarHeat.IntrinsicSignedTests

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

lemma row_card (n k : ℕ) : Fintype.card (Row n k) = 2*(n+1) + k := by
  simp [Row,mul_comm]

def Model.chart [Subsingleton (Fin k)] (m : Model a) :
    Restricted (Alg (Row n k)) X (factors n k) (cube (steps n)) :=
  m.restricted (all_planes n k) _ (periods k)

theorem Model.positive [Subsingleton (Fin k)] (m : Model a) (hn : 3 ≤ n)
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (d : HeatKernel (Alg (Row n k)) μ K) : Strict K :=
  ((m.chart.signed_classification m.symmetric d (family k hn)).1.out 2 1).mp
    (Or.inr (Or.inr rfl))

end
end PolarHeat.RotationGroup
