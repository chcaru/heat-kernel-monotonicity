/-
Convexity of the squared cosecant on a full period via its decreasing negative derivative.
-/
import PolarHeat.MixedMass

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section



variable {x y u v a b c d i j k : ℝ}


def fall (x : ℝ) := 2 * π * cos (π*x) / sin (π*x) ^ 3

lemma sine_positive (hx : 0 < x) (hl : x < 1) : 0 < sin (π*x) :=
  sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx) (mul_lt_of_lt_one_right pi_pos hl)

lemma cosec_deriv (hx : 0 < x) (hl : x < 1) : HasDerivAt cosec (-fall x) x := by
  have hp := sine_positive hx hl
  have hh := (hasDerivAt_const x (1:ℝ)).div
    ((((hasDerivAt_id' x).const_mul π).sin).pow 2) (pow_ne_zero _ hp.ne')
  convert! hh using 1
  simp only [fall,Pi.pow_apply]
  field_simp
  ring

lemma reflect_cosec (x : ℝ) : cosec (1-x) = cosec x := by
  simp only [cosec,mul_sub,mul_one,sin_pi_sub]

lemma reflect_fall (x : ℝ) : fall (1-x) = -fall x := by
  rw [fall,mul_sub,mul_one,sin_pi_sub,cos_pi_sub,mul_neg,neg_div,fall]

lemma sine_increases (hx : 0 < x) (h : x ≤ y) (hy : y ≤ 1/2) :
    sin (π*x) ≤ sin (π*y) :=
  sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [mul_pos pi_pos hx,pi_pos]) (by nlinarith [pi_pos]) (by gcongr)

lemma cosec_anti (hx : 0 < x) (h : x ≤ y) (hy : y ≤ 1/2) :
    cosec y ≤ cosec x := by
  unfold cosec
  have hp := sine_positive hx (by linarith)
  gcongr
  exact sine_increases hx h hy

lemma fall_pos (hx : 0 < x) (hl : x ≤ 1/2) : 0 ≤ fall x := by
  have hs := sine_positive hx (by linarith)
  have hc : 0 ≤ cos (π*x) := cos_nonneg_of_mem_Icc
    ⟨by linarith [pi_pos,mul_pos pi_pos hx],by nlinarith [pi_pos]⟩
  unfold fall
  positivity

lemma fall_left (hx : 0 < x) (h : x ≤ y) (hy : y ≤ 1/2) : fall y ≤ fall x := by
  have hs := sine_positive hx (by linarith)
  have hc : 0 ≤ cos (π*x) := cos_nonneg_of_mem_Icc
    ⟨by linarith [pi_pos,mul_pos pi_pos hx],by nlinarith [pi_pos]⟩
  unfold fall
  refine div_le_div₀ (by positivity) ?_ (by positivity) ?_
  · exact mul_le_mul_of_nonneg_left (cos_le_cos_of_nonneg_of_le_pi
      (mul_pos pi_pos hx).le (by nlinarith [pi_pos]) (by gcongr)) (by positivity)
  exact pow_le_pow_left₀ hs.le (sine_increases hx h hy) _

lemma fall_anti (hx : 0 < x) (h : x ≤ y) (hy : y < 1) : fall y ≤ fall x := by
  rcases le_total y (1/2) with hl|hl
  · exact fall_left hx h hl
  rcases le_total x (1/2) with hr|hr
  · have he := fall_pos (x := 1-y) (by linarith) (by linarith)
    rw [reflect_fall] at he
    linarith [fall_pos hx hr]
  have he := fall_left (x := 1-y) (y := 1-x) (by linarith) (by linarith) (by linarith)
  rwa [reflect_fall,reflect_fall,neg_le_neg_iff] at he
end
end PolarHeat.PDE
