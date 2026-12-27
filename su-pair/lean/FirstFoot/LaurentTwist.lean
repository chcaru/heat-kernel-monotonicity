/-
Alternating signs at the negative tilt and Bernoulli cancellation.
-/
import FirstFoot.LaurentStep

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open IntegerLaw

namespace Laurent

def twist (f : ℤ → ℝ) (i : ℤ) := (-1:ℝ)^i.natAbs*f i

variable {f : ℤ → ℝ}

theorem twist_sum (hf : Summable f) : Summable (twist f) := by
  refine Summable.of_norm_bounded hf.abs fun i => ?_
  simp [twist]

theorem ct_twist (f g : ℤ → ℝ) : ct f (twist g) = ct (twist f) g := by
  rw [ct,ct,conv,conv]
  exact tsum_congr fun i => by simp [twist]; ring

theorem twist_powers (a : ℝ) : twist (powers a) = powers (-a) := by
  funext i
  by_cases hi : 0 < i
  · rw [twist,powers,powers,if_pos hi,if_pos hi,show i.natAbs = i.toNat by omega,
      ← mul_pow,neg_one_mul]
  simp [twist,powers,hi]

theorem twist_back (a : ℝ) : twist (-rev (powers a)) = -rev (powers (-a)) := by
  rw [← twist_powers]
  funext i
  simp [twist,rev]

variable {a : ℝ} (ha : 0 < a)
include ha

theorem bern_label :
    conv (powers (-a)) (bern ha).mass = -D (bern ha).mass := by
  rw [conv_comm]
  funext k
  change conv (bit a) (powers (-a)) k = _
  rw [conv,(bit_eval a (fun j => powers (-a) (k-j))).tsum_eq,sub_zero,powers_step _ k]
  simp only [Pi.neg_apply,D,bern,bit]
  by_cases hk : k = 1
  · subst k
    simp [powers,div_eq_inv_mul]
  by_cases h0 : k = 0
  · subst k
    simp [powers]
  rw [if_neg hk,if_neg h0,if_neg hk]
  ring

theorem bern_rev_label :
    conv (-rev (powers (-a))) (bern ha).flip.mass = -D (bern ha).flip.mass := by
  change conv (-rev (powers (-a))) (rev (bern ha).mass) = -D (rev (bern ha).mass)
  rw [neg_conv,rev_conv,bern_label,rev_D]
  funext k
  simp [rev]
end Laurent

end
end HeatKernel.FirstFoot
