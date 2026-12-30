/-
A Gaussian estimate for paths with a length gap, uniform over the time division.
-/
import PolarHeat.GaussianPowers

open Filter Real Metric
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {s t a b d ρ : ℝ}

lemma split_cost (hs : 0 < s) (ht : s < t) (a b : ℝ) :
    (a+b)^2 / (4*t) ≤ a^2 / (4*s) + b^2 / (4*(t-s)) := by
  have hp := hs.trans ht
  have hv := sub_pos.mpr ht
  field_simp
  nlinarith only [sq_nonneg (a*(t-s)-b*s)]

lemma split_gaussian (hs : 0 < s) (ht : s < t) (hp : 0 < ρ) (hd : 0 ≤ d)
    (hab : d+2*ρ ≤ a+b) (ha : ρ ≤ a) (hb : ρ ≤ b) :
    exp ((ρ^2-b^2)/(4*(t-s))) * exp ((ρ^2-a^2)/(4*s)) ≤ exp (-(d^2)/(4*t)) := by
  rw [← exp_add,exp_le_exp,neg_div,le_neg]
  have hi := hs.trans ht
  have hu := sub_pos.mpr ht
  calc
    _ ≤ ((a-ρ)+(b-ρ))^2 / (4*t) := by
      exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hd (by linarith) _) (by positivity)
    _ ≤ _ := split_cost hs ht _ _
    _ ≤ _ := by
      rw [neg_add,add_comm,← neg_div,← neg_div]
      exact add_le_add (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
        (div_le_div_of_nonneg_right (by nlinarith) (by positivity))
end
end PolarHeat.Riemann
