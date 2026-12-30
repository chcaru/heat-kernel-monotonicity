/-
A normally summable bound from the half-time trace.
-/
import PolarHeat.EntireBand

open Finset Real Filter
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {ι : Type} (B : ι → Band V) {t : ℝ} (v : V)
    (hr : ∀ i, 0 ≤ (B i).rate) (ht : 0 < t)
    (hd : Summable fun i => (B i).mass * exp (-(B i).rate * (t/2)))

include hr ht hd

theorem wave_majorant {R : ℝ}  :
    ∃ a : ι → ℝ, Summable a ∧ ∀ i, ∀ z : ℂ, ‖z‖ ≤ R → ‖(B i).wave t v z‖ ≤ a i := by
  refine ⟨_,hd.mul_right (exp ((R * ‖v‖)^2 / (2*t))),fun i z hz => ?_⟩
  refine ((B i).wave_bound t v z).trans ?_
  simp only [mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (B i).mass_nonneg
  rw [exp_le_exp,← sub_le_iff_le_add',le_div_iff₀ (by positivity : 0 < 2*t)]
  have hs := sq_nonneg (t * √(B i).rate - R * ‖v‖)
  rw [sub_sq,mul_pow,sq_sqrt (hr i)] at hs
  nlinarith only [hs, mul_le_mul_of_nonneg_right hz
    (by positivity : 0 ≤ t * ‖v‖ * √(B i).rate)]

end
end PolarHeat
