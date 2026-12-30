/-
Algebraicity of cotangents at rational multiples of pi and of their rational linear combinations.
-/
import Mathlib.NumberTheory.Niven
import Mathlib.RingTheory.Algebraic.Integral

open Filter Real Finset
open scoped Topology

namespace PolarHeat.RationalTest
noncomputable section

variable {ι : Type}

theorem cot_algebraic (q : ℚ) : IsAlgebraic ℚ (cot (π*q)) := by
  rw [mul_comm,cot_eq_cos_div_sin,div_eq_mul_inv]
  apply (IsFractionRing.isAlgebraic_iff ℤ ℚ ℝ).mp
  exact (isAlgebraic_cos_rat_mul_pi q).mul (isAlgebraic_sin_rat_mul_pi q).inv

lemma linear (s : Finset ι) (u v : ι → ℚ) :
    IsAlgebraic ℚ (∑ i ∈ s, (v i:ℝ) * cot (π*u i)) :=
  (IsIntegral.sum _ fun i _ =>
    ((isAlgebraic_rat ℚ (v i)).mul (cot_algebraic (u i))).isIntegral).isAlgebraic

end
end PolarHeat.RationalTest
