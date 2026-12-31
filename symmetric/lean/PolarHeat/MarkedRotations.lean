/-
Mark the given projection to SO from its positive heat behavior, including the triality exception.
-/
import PolarHeat.OrthogonalForms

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

variable {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {Z : Type} [MetricSpace Z] [ChartedSpace B Z]
    [RiemannianBundle (fun z : Z => TangentSpace 𝓘(ℝ,B) z)]
    {r : Y → Z}

lemma listed_iff (k : ℕ) (hn : 3 ≤ n) (L : Submodule ℤ (W n)) :
    ClassicalType.Listed (steps n) (2 * k) 0 L ↔ (n = 3 ∧ k = 0) ∨ L = cube (steps n) := by
  have h : n ≠ 1 := by omega
  simp [ClassicalType.Listed,h]

lemma Model.marked [Subsingleton (Fin k)] (m : Model a) (hn : 3 ≤ n)
    {L : Submodule ℤ (W n)} (q : Restricted (Alg (Row n k)) X (factors n k) L) :
    (n = 3 ∧ k = 0) ∨ L = cube (steps n) := by
  letI := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  obtain ⟨μ,K,h⟩ := m.symmetric.kernel.1
  apply (listed_iff k hn L).mp
  exact ((q.signed_classification m.symmetric h (family k hn)).1.out 1 2).mp (m.positive hn h)

end
end PolarHeat.RotationGroup
