/-
The Euclidean norm of the two arc lengths respects coordinatewise triangle inequalities.
-/
import PolarHeat.RoundParametrization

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

def lengths (r ρ : ℝ) (a b : Pair E) : Two ℝ := WithLp.toLp 2 (arc r a.1 b.1,arc ρ a.2 b.2)

def path (r ρ : ℝ) (a b : Pair E) := ‖lengths r ρ a b‖

lemma path_sq : path r ρ a b ^ 2 = pairCost r ρ a b := by
  rw [path,WithLp.prod_norm_sq_eq_of_L2]
  simp [lengths,pairCost,sq_abs]

lemma path_symm : path r ρ a b = path r ρ b a := by
  simp only [path,lengths,arc,real_inner_comm a.1.val b.1.val,real_inner_comm a.2.val b.2.val]

lemma path_anti : path r ρ (anti a) b = path r ρ a (anti b) := by
  simp [path,lengths,arc,anti,opposite]

lemma path_triangle (hr : 0 < r) (hρ : 0 < ρ)
    (h₁ : arc r a.1 c.1 ≤ arc r a.1 b.1 + arc r b.1 c.1)
    (h₂ : arc ρ a.2 c.2 ≤ arc ρ a.2 b.2 + arc ρ b.2 c.2) :
    path r ρ a c ≤ path r ρ a b + path r ρ b c := by
  refine le_trans ?_ (norm_add_le (lengths r ρ a b) (lengths r ρ b c))
  unfold path
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),WithLp.prod_norm_sq_eq_of_L2,
    WithLp.prod_norm_sq_eq_of_L2]
  simp only [Real.norm_eq_abs,sq_abs]
  exact add_le_add (pow_le_pow_left₀ (mul_nonneg hr.le (arccos_nonneg _)) h₁ _)
    (pow_le_pow_left₀ (mul_nonneg hρ.le (arccos_nonneg _)) h₂ _)

end JointMetric
end
end PolarHeat.Round
