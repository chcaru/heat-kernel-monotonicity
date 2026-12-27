/-
Equality with the peak would identify two translates at half time.
Every class mode has nonzero heat multiplier, so the trace test
recovers the pole. This argument works in every degree.
-/
import SmallRanks.Peak

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open MeasureTheory

variable {n : ℕ} {t : ℝ} {a b : SU n}

theorem separates_poles (hn : 0 < n) (ht : 0 < t)
    (he : heat t a = heat t b) {G : Mat n → ℂ} (hg : Test hn G) (c : ℂ) :
    (c*G a.val).re = (c*G b.val).re := by
  induction hg generalizing c with
  | zero => rfl
  | mode p =>
    apply mul_left_cancel₀ (exp_pos (-t*casimir p)).ne'
    rw [← action_chi hn c p a ht,← action_chi hn c p b ht,action,he,action]
  | scale d _ ih => simpa only [mul_assoc] using ih (c*d)
  | add _ _ ih ig => simp only [mul_add,Complex.add_re,ih,ig]

theorem equal_pole (hn : 0 < n) (ht : 0 < t)
    (he : heat t (1:SU n) = heat t b) : b = 1 := by
  obtain ⟨G,hg,hG⟩ := bump_mode hn 1
  have hh := separates_poles hn ht he hg 1
  rw [one_mul,one_mul,hG,hG,pow_one,pow_one,Complex.ofReal_re,Complex.ofReal_re] at hh
  exact bump_top b hh.le

theorem product_heat (hn : 0 < n) (ht : 0 < t) (a b : SU n) :
    (∫ x, heat t a x * heat t b x ∂haar hn) = heat (t+t) a b := by
  simpa only [heat_symm hn ht b] using heat_convolution hn ht ht a b

theorem heat_drop (hn : 0 < n) (ht : 0 < t) (a b : SU n) :
    (∫ x, (heat t a x - heat t b x)^2 ∂haar hn) =
      2 * (density (t+t) (1:SU n) - heat (t+t) a b) := by
  have hc (a : SU n) : Continuous (heat t a) :=
    (density_cont hn ht).comp (continuous_const.mul continuous_id)
  have hi (a b : SU n) : Integrable (fun x => heat t a x * heat t b x) (haar hn) :=
    haar_integrable hn ((hc a).mul (hc b))
  have hp (p q : ℝ) : (p-q)^2 = (p*p+q*q) - (p*q+q*p) := by ring
  simp only [hp]
  rw [integral_sub ((hi a a).fun_add (hi b b)) ((hi a b).fun_add (hi b a)),
    integral_add (hi a a) (hi b b),integral_add (hi a b) (hi b a)]
  simp only [product_heat hn ht,heat_symm hn (add_pos ht ht) b a]
  simp only [heat,inv_mul_cancel]
  ring

theorem peak_strict (hn : 0 < n) (ht : 0 < t) (hb : b ≠ 1) :
    density t b < density t (1:SU n) := by
  let s := t/2
  have hs : 0 < s := half_pos ht
  let F := fun x => (heat s 1 x - heat s b x)^2
  have hc (a : SU n) : Continuous (heat s a) :=
    (density_cont hn hs).comp (continuous_const.mul continuous_id)
  have hf : Continuous F := ((hc _).sub (hc b)).pow _
  have hp : 0 < ∫ x, F x ∂haar hn := by
    refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun e => ?_
    have hg := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) (haar_integrable hn hf)).mp e.symm
    have hz := (hf.ae_eq_iff_eq (haar hn) continuous_zero).mp hg
    apply hb
    apply equal_pole hn hs
    funext x
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp (congrFun hz x))
  unfold F s at hp
  rw [heat_drop hn hs,add_halves,heat,inv_one,one_mul] at hp
  linarith

end
end HeatKernel.FirstFoot.SmallRanks
