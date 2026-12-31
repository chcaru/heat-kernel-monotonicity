/-
The quotient by all coweights identifies precisely the pairs of opposite matrices.
-/
import PolarHeat.RotationAntipodes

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

def Projective (a : X ≃ SO (Row n 0)) {Y : Type} [MetricSpace Y] (p : X → Y) : Prop :=
  LocalCover p ∧ ∀ x y, p y = p x ↔ read a y = read a x ∨ read a y = - read a x

omit [MetricSpace X] [ChartedSpace (Alg (Row n 0)) X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,Alg (Row n 0)) x)] in
lemma read_injective (a : X ≃ SO (Row n 0)) : Function.Injective (read a) :=
  fun _ _ e => a.injective (Subtype.ext e)

include d in
lemma Model.projective_fibers (hn : 3 ≤ n)
    (h : ∀ x y z, read a z = -read a y → read a (R.s x z) = -read a (R.s x y))
    (c : LocalCover p) : Projective a p ↔ d.Fibers (half (steps n)) p := by
  have hw := projective_weight m hn
  have e (x y : X) : (∃ z ∈ half (steps n), d.move z x = y) ↔
      read a y = read a x ∨ read a y = - read a x := by
    rw [← hw]
    constructor
    · rintro ⟨z,hz,rfl⟩
      by_cases he : z ∈ cube (steps n)
      · exact .inl (congrArg (read a) ((d.stabilizes hz x).mpr he))
      exact .inr (m.neg_move d hn h hz he x)
    rintro (g|g)
    · exact ⟨0,Submodule.zero_mem _,(d.zero x).trans ((read_injective a g).symm)⟩
    have hh : halfSum (steps n) ∈ coweights (factors n 0) := hw.symm ▸ half_mem n
    exact ⟨_,hh,read_injective a ((m.neg_move d hn h hh (steps_chart n).halfSum_out x).trans g.symm)⟩
  exact ⟨fun g x y => (g.2 x y).trans (e x y).symm,fun g => ⟨c,fun x y =>
    (g x y).trans (e x y)⟩⟩

end
end PolarHeat.RotationGroup
