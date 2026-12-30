/-
Triangle inequality on representatives, allowing independent choices of the antipodal lift.
-/
import PolarHeat.ArcPairLengths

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

def gap (r ρ : ℝ) (a b : Pair E) := min (path r ρ a b) (path r ρ a (anti b))

lemma gap_sq : gap r ρ a b ^ 2 = min (pairCost r ρ a b) (pairCost r ρ a (anti b)) := by
  rw [← path_sq,← path_sq]
  unfold gap path
  rcases le_total ‖lengths r ρ a b‖ ‖lengths r ρ a (anti b)‖ with h|h
  · rw [min_eq_left h,min_eq_left (pow_le_pow_left₀ (norm_nonneg _) h _)]
  rw [min_eq_right h,min_eq_right (pow_le_pow_left₀ (norm_nonneg _) h _)]

lemma gap_self (a : Pair E) : gap r ρ a a = 0 := by
  have h : 0 ≤ pairCost r ρ a (anti a) := by unfold pairCost; positivity
  rw [← sq_eq_zero_iff,gap_sq,show pairCost r ρ a a = 0 by simp [pairCost,arc_self],
    min_eq_left h]

lemma gap_symm (a b : Pair E) : gap r ρ a b = gap r ρ b a := by
  rw [gap,gap,path_symm (a := a) (b := b),path_symm (a := a) (b := anti b),path_anti]

lemma gap_triangle
    (h : ∀ a b c : Pair E, path r ρ a c ≤ path r ρ a b + path r ρ b c)
    (a b c : Pair E) : gap r ρ a c ≤ gap r ρ a b + gap r ρ b c := by
  unfold gap
  rcases le_total (path r ρ a b) (path r ρ a (anti b)) with e|e <;>
    rcases le_total (path r ρ b c) (path r ρ b (anti c)) with f|f
  · rw [min_eq_left e,min_eq_left f]
    exact min_le_of_left_le (h _ _ _)
  · rw [min_eq_left e,min_eq_right f]
    exact min_le_of_right_le (h _ _ _)
  · rw [min_eq_right e,min_eq_left f]
    apply min_le_of_right_le
    simpa only [path_anti,anti_anti] using h a (anti b) (anti c)
  rw [min_eq_right e,min_eq_right f,← path_anti (a := b) (b := c)]
  exact min_le_of_left_le (h _ _ _)

end JointMetric
end
end PolarHeat.Round
