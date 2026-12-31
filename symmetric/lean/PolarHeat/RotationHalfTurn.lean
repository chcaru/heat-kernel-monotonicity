/-
The nonperiod coweights send the identity to its negative in SO.
-/
import PolarHeat.RotationReflections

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

lemma Model.on_axis (m : Model a) (x : W n) :
    read a ((m.chart.expo ∘ m.chart.J.axis) x) = exp (toral n 0 x).val := by
  change (a (a.symm (expo (toral n 0 x)))).val = _
  rw [a.apply_symm_apply]
  rfl

include d in
lemma Model.neg_pole (hn : 3 ≤ n) {z : W n}
    (hz : z ∈ coweights (factors n 0)) (hz' : z ∉ cube (steps n)) :
    read a (d.move z ((m.chart.expo ∘ m.chart.J.axis) 0)) =
      -read a ((m.chart.expo ∘ m.chart.J.axis) 0) := by
  have he : halfSum (steps n) ∈ coweights (factors n 0) :=
    (projective_weight m hn).symm ▸ half_mem _
  have ht : z - halfSum (steps n) ∈ cube (steps n) :=
    half_cases ((projective_weight m hn) ▸ hz) hz'
  have h₀ : exp (toral n 0 0).val = 1 := (periods 0 _).mpr (Submodule.zero_mem _)
  rw [(d.free _ hz _ he _).mpr ht,d.translates he,m.on_axis,m.on_axis,half_exp,h₀]

end
end PolarHeat.RotationGroup
