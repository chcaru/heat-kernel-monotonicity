/-
Arc distance, the product distance, and the metric on the simultaneous antipodal quotient.
-/
import PolarHeat.SliceMotion
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Round
noncomputable section

open scoped RealInnerProductSpace


open Module

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : ℝ}
    {X Y : Type} [MetricSpace X] [MetricSpace Y]


abbrev UnitVec (E : Type) [NormedAddCommGroup E] := {x : E // ‖x‖ = 1}
abbrev Pair (E : Type) [NormedAddCommGroup E] := UnitVec E × UnitVec E

def opposite (x : UnitVec E) : UnitVec E := ⟨-x.val, by rw [norm_neg,x.property]⟩

def anti (p : Pair E) : Pair E := (opposite p.1,opposite p.2)

def arc (r : ℝ) (x y : UnitVec E) := r * arccos ⟪x.val,y.val⟫

def cost (r : ℝ) (p q : Pair E) := arc r p.1 q.1 ^ 2 + arc r p.2 q.2 ^ 2

/-- Isometric to a pair of equally scaled round spheres modulo the
simultaneous antipodal action. E is the ambient Euclidean space. -/
def Joint (X : Type) [MetricSpace X] :=
  ∃ (E : Type) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (_ : FiniteDimensional ℝ E), 3 ≤ finrank ℝ E ∧
    ∃ (r : ℝ), 0 < r ∧ ∃ p : Pair E → X, Function.Surjective p ∧
    ∀ a b, dist (p a) (p b) ^ 2 = min (cost r a b) (cost r a (anti b))

lemma arc_le (hr : 0 < r) (x y : UnitVec E) :
    arc r x y ^ 2 ≤ (r*π)^2 :=
  pow_le_pow_left₀ (mul_nonneg hr.le (arccos_nonneg _))
    (mul_le_mul_of_nonneg_left (arccos_le_pi _) hr.le) _

lemma farthest (hr : 0 < r) {x y : UnitVec E} (h : arc r x y ^ 2 = (r*π)^2) :
    y = opposite x := by
  have e := (sq_eq_sq₀ (mul_nonneg hr.le (arccos_nonneg _))
    (mul_nonneg hr.le pi_pos.le)).mp h
  have he := arccos_eq_pi.mp (mul_left_cancel₀ hr.ne' e)
  apply Subtype.ext
  change y.val = -x.val
  rw [eq_neg_iff_add_eq_zero,add_comm,← norm_eq_zero,← sq_eq_zero_iff,
    norm_add_sq_real,x.property,y.property]
  nlinarith [sq_nonneg ‖x.val+y.val‖,norm_add_sq_real x.val y.val,x.property,y.property]

lemma joint_farthest (hr : 0 < r) {a b : Pair E} (h : cost r a b = 2*(r*π)^2) :
    b = anti a := by
  unfold cost at h
  exact Prod.ext (farthest hr (by linarith [arc_le hr a.1 b.1,arc_le hr a.2 b.2]))
    (farthest hr (by linarith [arc_le hr a.1 b.1,arc_le hr a.2 b.2]))
end
end PolarHeat.Round
