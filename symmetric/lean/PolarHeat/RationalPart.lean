/-
For the weighted logarithmic derivative at rational arguments, a nonzero rational part suffices.
-/
import PolarHeat.RationalCotangent
import PolarHeat.PiTranscendence
import PolarHeat.JacobiLog

open Filter Real Finset
open scoped Topology

namespace PolarHeat.RationalTest
noncomputable section

variable {ι : Type}

lemma separate {A : ℚ} {B : ℝ} (hA : A ≠ 0) (hB : IsAlgebraic ℚ B) :
    (A:ℝ) - π * B ≠ 0 := by
  have ha : (A:ℝ) ≠ 0 := by exact_mod_cast hA
  intro he
  have hk := sub_eq_zero.mp he
  have hb : B ≠ 0 := right_ne_zero_of_mul (hk ▸ ha : π * B ≠ 0)
  have hp : π = (A:ℝ)*B⁻¹ := by rw [hk,mul_inv_cancel_right₀ hb]
  apply pi_transcendental
  rw [hp]
  exact (isAlgebraic_rat ℚ A).mul hB.inv

theorem rational_part (s : Finset ι) (u v : ι → ℚ) (h : (∑ i ∈ s, v i / u i) ≠ 0) :
    ∑ i ∈ s, (v i:ℝ) * fSlope (u i) ≠ 0 := by
  convert! separate h (linear s u v) using 1
  push_cast
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by unfold fSlope; ring

end
end PolarHeat.RationalTest
