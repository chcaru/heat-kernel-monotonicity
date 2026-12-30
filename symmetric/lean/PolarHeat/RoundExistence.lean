/-
The joint quotient exists at every pair of positive radii.
-/
import PolarHeat.JointMetricQuotient
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r ρ : ℝ}

variable {X : Type} [MetricSpace X] {p : Pair E → X}

namespace JointMetric

variable {c : Pair E}

lemma arc_triangle (hr : 0 < r) (x y z : UnitVec E) :
    arc r x z ≤ arc r x y + arc r y z := by
  have h := InnerProductGeometry.angle_le_angle_add_angle x.val y.val z.val
  simp only [InnerProductGeometry.angle,x.property,y.property,z.property,mul_one,div_one] at h
  rw [arc,arc,arc,← mul_add]
  exact mul_le_mul_of_nonneg_left h hr.le

theorem projection (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (hr : 0 < r) (hρ : 0 < ρ) :
    ∃ (Y : Type) (_ : MetricSpace Y) (p : Pair E → Y), Projection r ρ p :=
  realize E hr hρ (fun a b c => path_triangle hr hρ (arc_triangle hr a.1 b.1 c.1)
    (arc_triangle hρ a.2 b.2 c.2))

end JointMetric
end
end PolarHeat.Round
