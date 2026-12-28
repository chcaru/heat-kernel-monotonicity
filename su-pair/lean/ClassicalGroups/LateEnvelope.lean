/-
Comparison of the high-Casimir tail with an earlier pole value.
-/
import ClassicalGroups.LowFrequency

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


structure Range (n : ℕ) : Prop where
  big : (32:ℝ) ≤ n
  scaled : 128 ≤ bound n
  short : Moves.window n ≤ (n:ℝ)/16

theorem range_eventually : ∀ᶠ n : ℕ in atTop, Range n := by
  filter_upwards [Moves.slow,Moves.grows.eventually (eventually_ge_atTop 134),
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (32:ℝ))] with n h hu hn
  exact ⟨hn,by unfold bound;linarith,by nlinarith⟩

theorem Range.hn (h : Range n) : 2 ≤ n := by
  exact_mod_cast (show (2:ℝ) ≤ n by linarith [h.big])

theorem Range.late_pos (h : Range n) (ht : Moves.window n ≤ n*t) : 0 < t := by
  have hh := h.scaled
  unfold bound at hh
  exact pos_of_mul_pos_right (by linarith : 0 < n*t) (by positivity)

def loss (n : ℕ) (t : ℝ) := n*exp (-(n*t)-n/8)

theorem Range.penalty (h : Range n) (ht : Moves.window n ≤ n*t)
    {c : ℝ} (hc : (n:ℝ)^2/16 ≤ c) :
    c*exp (-t*c) ≤ loss n t * exp (-(bound n/n)*c) := by
  have hn : (0:ℝ) < n := by linarith [h.big]
  have hh : (n:ℝ) ≤ c := by nlinarith [h.big]
  have he : c ≤ n*exp (c/n) := by
    rw [← div_le_iff₀' hn]
    linarith [add_one_le_exp (c/n)]
  refine (mul_le_mul_of_nonneg_right he (exp_pos _).le).trans ?_
  rw [loss,mul_assoc,mul_assoc (n:ℝ),← exp_add,← exp_add]
  apply mul_le_mul_of_nonneg_left _ hn.le
  apply exp_le_exp.mpr
  rw [bound]
  field_simp
  linarith [mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr hh),
    mul_le_mul_of_nonneg_right h.short hn.le,sq_nonneg (n:ℝ)]

theorem decays (h : Range n) (ht : Moves.window n ≤ n*t) (m : Fin n → ℤ) :
    (1/2)*Winding.tilted 1 t m -
      2*loss n t * Transitions.mass (bound n/n) m ≤ decay t m := by
  have hh : decay t m = cosine 1 m * Winding.tilted 1 t m := by
    rw [decay,Transitions.wave,Winding.tilted,Transitions.mass,pow_one];ring
  rw [hh]
  by_cases hs : size m = 0
  · simp [Winding.tilted,Transitions.mass,hs]
  have he : 0 ≤ Winding.tilted 1 t m := by
    rw [Winding.tilted,pow_one]
    exact mul_nonneg (energy_nonneg h.hn hs) (mass_nonneg _ _)
  have hl : 0 ≤ loss n t := by unfold loss;positivity
  rcases le_total (casimir m) ((n:ℝ)^2/16) with hm|hm
  · refine le_trans (sub_le_self _ (mul_nonneg (mul_nonneg (by norm_num) hl) (mass_nonneg _ _))) ?_
    exact mul_le_mul_of_nonneg_right (low (by have := h.hn;omega) hs hm) he
  have hf : Winding.tilted 1 t m ≤ loss n t * Transitions.mass (bound n/n) m := by
    rw [Winding.tilted,pow_one,Transitions.mass,Transitions.mass]
    convert mul_le_mul_of_nonneg_left (h.penalty ht hm)
      (by positivity : 0 ≤ size m^2 / (n.factorial:ℝ)) using 1 <;> first | rfl | ring
  have hp := mul_le_mul_of_nonneg_right (abs_le.mp (cos_abs 1 m)).1 he
  linarith


theorem Range.cost (h : Range n) (b : Fin n) :
    loss n t * Middle.pole n (bound n/n) ≤ n*exp (-(n*t)) := by
  have hl : 0 ≤ loss n t := by unfold loss;positivity
  refine (mul_le_mul_of_nonneg_left (pole_ceiling (Fin.pos b) h.scaled) hl).trans ?_
  rw [loss,mul_assoc,← exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact exp_le_exp.mpr (by linarith [h.big])

theorem Range.profit (h : Range n) (b : Fin n) (ht : 0 < t) :
    2*loss n t * Middle.pole n (bound n/n) < (1/2)*(-deriv (Middle.pole n) t) := by
  have hi := pole_min (Fin.pos b) ht
  have he := Moves.exponential h.hn b ht
  rw [Middle.energy,le_div_iff₀ (by linarith)] at he
  have hf := (le_mul_of_one_le_right (by positivity) hi).trans he
  have hn : 512*(n:ℝ) < (n:ℝ)^3 := by
    have hh : 512 < (n:ℝ)^2 := by nlinarith [h.big]
    linarith [mul_lt_mul_of_pos_right hh (by linarith [h.big] : (0:ℝ) < n)]
  linarith [h.cost (t:=t) b,mul_lt_mul_of_pos_right hn (exp_pos (-(n*t)))]


theorem Range.decreasing (h : Range n) (b : Fin n) (ht : Moves.window n ≤ n*t) :
    deriv (ShortTime.F b) t < 0 := by
  have hp := h.late_pos ht
  have hs : 0 < bound n/n := div_pos (by linarith [h.scaled]) (by linarith [h.big])
  have hx : 0 < t/2 := by positivity
  have hm : Summable fun m : Label n => decay t m.val := by
    apply ((mass_sum b hx).mul_left (t/2)⁻¹).of_norm_bounded
    intro m
    rw [Real.norm_eq_abs]
    exact bound_decay h.hn hx (by linarith) _
  have hu := ((Moves.energy_sum b hp).mul_left (1/2)).sub ((Moves.pole_sum b hs).mul_left (2*loss n t))
  unfold ShortTime.F
  rw [time_derivative h.hn b hp, neg_lt_zero]
  refine (sub_pos.mpr (h.profit b hp)).trans_le ?_
  refine hasSum_le ?_ hu hm.hasSum
  exact fun m => decays h ht m.val
end
end HeatKernel.FirstFoot.LateTime
