/-
Transport the half-period from the identity to every point by the midpoint symmetry.
-/
import PolarHeat.RotationHalfTurn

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

variable (m : Model a) {R : Reflections (Alg (Row n 0)) X}
    (d : CentralAction (factors n 0) (cube (steps n)) (m.chart.expo ∘ m.chart.J.axis) R.s)

include d in
lemma Model.neg_move (hn : 3 ≤ n)
    (h : ∀ x y z, read a z = -read a y → read a (R.s x z) = -read a (R.s x y))
    {z : W n} (hz : z ∈ coweights (factors n 0)) (hz' : z ∉ cube (steps n)) (x : X) :
    read a (d.move z x) = -read a x := by
  haveI := m.compact
  let y := (m.chart.expo ∘ m.chart.J.axis) 0
  have hg := (coweights (factors n 0)).neg_mem hz
  obtain ⟨γ,hγ,hy,hx⟩ := R.joined y x
  have e : R.s (γ (1/2)) y = x := by
    rw [← hy,← hx]
    exact R.metric.midpoint hγ
  have t := h (γ (1/2)) y _ (m.neg_pole d hn hg (by simpa using hz'))
  rwa [d.reverses _ hg,neg_neg,e] at t

end
end PolarHeat.RotationGroup
