/-
Construct PSO as a Riemannian quotient and identify its periods for every symmetric model.
-/
import PolarHeat.RotationProjectiveFibers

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

theorem Model.projective_exists (m : Model a) (hn : 3 ≤ n) :
    ∃ (Z : Type) (_ : MetricSpace Z) (B : Type) (_ : NormedAddCommGroup B)
      (_ : InnerProductSpace ℝ B) (_ : FiniteDimensional ℝ B) (_ : ChartedSpace B Z)
      (_ : RiemannianBundle (fun z : Z => TangentSpace 𝓘(ℝ,B) z)) (r : X → Z),
      Riemann.Symmetric B Z ∧ Projective a r := by
  obtain ⟨R,h⟩ := m.point_neg
  obtain ⟨d⟩ := m.chart.central_action m.symmetric R
  have hi := (projective_weight m hn).symm.le
  haveI := discrete_full ((family 0 hn).full_span (simple n 0)) hi
  obtain ⟨Z,b,B,v,w,f,j,i,r,u,c,hf,-⟩ := m.chart.intermediate m.symmetric R d (cube_le _) hi
  exact ⟨Z,b,B,v,w,f,j,i,r,u,(m.projective_fibers d hn h c).mpr hf⟩

theorem Model.projective_chart (m : Model a) (hn : 3 ≤ n) (u : Riemann.Symmetric T Y)
    (c : Projective a p) : Nonempty (Restricted T Y (factors n 0) (half (steps n))) := by
  obtain ⟨R,h⟩ := m.point_neg
  obtain ⟨d⟩ := m.chart.central_action m.symmetric R
  have hf := (m.projective_fibers d hn h c.1).mp c
  have hm := m.chart.marked m.symmetric R d u c.1 (cube_le _) (projective_weight m hn).symm.le hf
  exact hm.flat.nonempty

end
end PolarHeat.RotationGroup
