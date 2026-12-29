/-
The three early sums are nonzero. Directions are scaled by the product of the endpoint marks.
-/
import PolarHeat.E6Data
import PolarHeat.E7Data
import PolarHeat.E8Data
import PolarHeat.ExactAngles

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section




lemma early_six : earlySum E6.e E6.roots = -125/6+10*π*tan (π/5) := by
  rw [earlySum,root_totals6]
  norm_num [evaluate,show E6.e.N=5 by rfl,fSlope]

  have hc : cos (π/5) ≠ 0 := by rw [cos_pi_div_five];positivity
  rw [show π*(1/5)=π/5 by ring,show π*(2/5)=2*(π/5) by ring,
    show π*(3/5)=π-2*(π/5) by ring,show π*(4/5)=π-π/5 by ring,
    cot_complement,cot_complement,← cot_double fifth_pos.ne' hc]
  ring

lemma early_seven : earlySum E7.e E7.roots = 351/5-14*π*√3 := by
  rw [earlySum,root_totals7]
  norm_num [evaluate,show E7.e.N=6 by rfl,fSlope]
  rw [show π*(1/6)=π/6 by ring,show π*(1/3)=π/3 by ring,
    show π*(2/3)=π-π/3 by ring,show π*(5/6)=π-π/6 by ring,
    cot_complement,cot_complement]
  simp only [cot_eq_cos_div_sin,cos_pi_div_six,sin_pi_div_six,cos_pi_div_three,sin_pi_div_three]
  have hh : 0 < √3 := by positivity
  field_simp
  nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤3),
    congrArg (fun a => π*a) (sq_sqrt (by norm_num : (0:ℝ)≤3))]

lemma early_eight : earlySum E8.e E8.roots = -2624/35+(80*√2-88)*π := by
  rw [earlySum,root_totals8]
  norm_num [evaluate,show E8.e.N=8 by rfl,fSlope]
  rw [show π*(1/8)=π/8 by ring,show π*(1/4)=π/4 by ring,show π*(3/8)=3*π/8 by ring,
    show π*(5/8)=π-3*π/8 by ring,show π*(3/4)=π-π/4 by ring,
    show π*(7/8)=π-π/8 by ring,cot_complement,cot_complement,cot_complement,
    cot_one_eighth,cot_three_eighths,show cot (π/4)=1 by
      rw [cot_eq_cos_div_sin,cos_pi_div_four,sin_pi_div_four,div_self (by positivity)]]
  ring


lemma early_six_pos : 0 < earlySum E6.e E6.roots := by
  rw [early_six]
  nlinarith [mul_lt_mul_of_pos_left fifth_bound pi_pos,pi_gt_d2]

lemma early_seven_neg : earlySum E7.e E7.roots < 0 := by
  rw [early_seven]
  have hs : 17/10 < √3 := by rw [lt_sqrt (by norm_num)];norm_num
  nlinarith [mul_lt_mul_of_pos_left hs pi_pos,pi_gt_d2]

lemma early_eight_pos : 0 < earlySum E8.e E8.roots := by
  rw [early_eight]
  have hs : 141/100 < √2 := by rw [lt_sqrt (by norm_num)];norm_num
  nlinarith [mul_lt_mul_of_pos_left hs pi_pos,pi_gt_d2]
end
end PolarHeat.Exceptional
