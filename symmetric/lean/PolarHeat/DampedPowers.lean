/-
Summability from an injective polynomially bounded index.
-/
import PolarHeat.CountLevels

open Filter Real
open scoped Topology

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {ι : Type} {t C : ℝ} {r : ι → ℝ} {n : ℕ}

/-- Absorb any power of one plus the eigenvalue into the heat factor. -/
lemma absorb (ht : 0 < t) (n : ℕ) :
    ∃ A > (0:ℝ), ∀ x : ℝ, 0 ≤ x → (x+1)^n * Real.exp (-x*t) ≤ A := by
  refine ⟨(n.factorial : ℝ) * Real.exp t / t^n,by positivity,fun x hx => ?_⟩
  have h := Real.pow_div_factorial_le_exp ((x+1)*t) (by positivity) n
  rw [div_le_iff₀ (by positivity),mul_pow] at h
  rw [le_div_iff₀ (by positivity),mul_right_comm]
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq ?_
  rw [mul_right_comm,← exp_add,show (x+1)*t + -x*t = t by ring,mul_comm]

theorem moments {l : ι → ℕ} (hl : Function.Injective l) (hp : ∀ i, 0 < l i)
    (hr : ∀ i, 0 ≤ r i) (h : ∀ i, (l i : ℝ) ≤ C * (r i + 1)^n)
    (ht : 0 < t) (k : ℕ) : Summable (fun i => (r i + 1)^k * Real.exp (-r i*t)) := by
  obtain ⟨A,ha,hA⟩ := absorb ht (k + n*2)
  have hs := (Real.summable_one_div_nat_pow.mpr (show 1 < 2 by decide)).comp_injective hl
  refine Summable.of_nonneg_of_le (fun i => by have := hr i; positivity) ?_
    (hs.mul_left (C ^ 2 * A))
  intro i
  have hi := hr i
  have hi' : 0 < (l i : ℝ) := by exact_mod_cast hp i
  simp only [Function.comp_apply,mul_one_div,le_div_iff₀ (sq_pos_of_pos hi')]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hi'.le (h i) 2)
    (by positivity : 0 ≤ (r i + 1)^k * Real.exp (-r i*t))).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (hA _ hi) (sq_nonneg C))
  rw [pow_add,pow_mul]
  ring

end
end PolarHeat.Riemann.Modes
