/-
The negative time derivative from the end of the short-time interval up to (log n + 20)/n.
-/
import ClassicalGroups.LogWindow

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Moves
noncomputable section

open Weyl Transitions

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


theorem middle :
    ∀ᶠ n : ℕ in atTop, ∀ b : Fin n, ∀ t : ℝ, 16*π^2/(n:ℝ)^2 ≤ t →
      n*t ≤ window n → deriv (ShortTime.F b) t < 0 := by
  filter_upwards [slow,eventually_ge_atTop 3,tendsto_natCast_atTop_atTop.eventually
    (eventually_ge_atTop (10000*exp threshold))] with n hs hn hh
  intro b t h1 h2
  have hn' := Fin.pos b
  have ht : 0 < t := lt_of_lt_of_le (by positivity) h1
  refine Middle.negative hn b ht (tilt_small hn' hs ht h2) ?_
  rcases le_total ((n:ℝ)*t) 1 with h|h
  · exact small hn b ht h h1
  have he := big_mass hh hn' h h2
  have hl := exponential (by omega) b ht
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg t)]

theorem first_interval :
    ∀ᶠ n : ℕ in atTop, ∀ b : Fin n, ∀ T : ℝ, ShortTime.Peak n T →
      ∀ t : ℝ, π^2/T < t → n*t ≤ window n → deriv (ShortTime.F b) t < 0 := by
  filter_upwards [middle] with n hm
  intro b T p t ht he
  rcases le_total t (16*π^2/(n:ℝ)^2) with hs|hs
  · exact p.sinking b ht hs
  exact hm b t hs he
end
end HeatKernel.FirstFoot.Moves
