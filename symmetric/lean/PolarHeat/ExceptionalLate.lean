/-
Late sums for the three first-weight orbits, with signed integer heights before reduction modulo the period.
-/
import PolarHeat.ExceptionalEarly

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section




lemma late_six : lateSum E6.e E6.waves E6.δ =
    10 * sin (2*(π/5)) - 20*sin (π/5) := by
  rw [lateSum,wave_totals6]
  norm_num [evaluate,show E6.e.N=5 by rfl,show E6.δ=3 by rfl]
  rw [show 2*π*(1/5)=2*(π/5) by ring,
    show 2*π*(2/5)=π-π/5 by ring,
    show 2*π*(3/5)=π/5+π by ring,
    show 2*π*(4/5)=π-2*(π/5)+π by ring]
  simp only [sin_add_pi,sin_pi_sub]
  ring

lemma late_seven : lateSum E7.e E7.waves E7.δ = 6*√3 := by
  rw [lateSum,wave_totals7]
  norm_num [evaluate,show E7.e.N=6 by rfl,show E7.δ=2 by rfl]
  rw [show 2*π*(1/6)=π/3 by ring,
    show 2*π*(1/3)=π-π/3 by ring,
    show 2*π*(2/3)=π/3+π by ring,
    show 2*π*(5/6)=π-π/3+π by ring]
  simp only [sin_add_pi,sin_pi_sub,sin_pi_div_three]
  ring

lemma late_eight : lateSum E8.e E8.waves E8.δ = 112-80*√2 := by
  rw [lateSum,wave_totals8]
  norm_num [evaluate,show E8.e.N=8 by rfl,show E8.δ=1 by rfl]
  rw [show 2*π*(1/8)=π/4 by ring,
    show 2*π*(1/4)=π/2 by ring,
    show 2*π*(3/8)=π-π/4 by ring,
    show 2*π*(5/8)=π/4+π by ring,
    show 2*π*(3/4)=π/2+π by ring,
    show 2*π*(7/8)=π-π/4+π by ring]
  simp only [sin_add_pi,sin_pi_sub,sin_pi_div_four,sin_pi_div_two]
  ring


lemma late_six_neg : lateSum E6.e E6.waves E6.δ < 0 := by
  have hh : cos (π/5) < 1 := by
    rw [cos_pi_div_five]
    have : √5 < 3 := by rw [sqrt_lt (by norm_num) (by norm_num)];norm_num
    linarith
  rw [late_six,sin_two_mul]
  linarith only [mul_lt_of_lt_one_right fifth_pos hh]

lemma late_seven_pos : 0 < lateSum E7.e E7.waves E7.δ := by rw [late_seven]; positivity

lemma late_eight_neg : lateSum E8.e E8.waves E8.δ < 0 := by
  rw [late_eight]
  have hs : 7/5 < √2 := by rw [lt_sqrt (by norm_num)];norm_num
  linarith
end
end PolarHeat.Exceptional
