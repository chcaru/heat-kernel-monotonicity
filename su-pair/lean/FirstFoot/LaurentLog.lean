/-
The full logarithmic derivative of the two reciprocal series.
-/
import FirstFoot.LaurentSigns

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open IntegerLaw

namespace Laurent

def logarithm (X : ℤ → ℝ) (c : ℝ) (k : ℤ) := ∑' i, tail X c i k

variable {n : ℕ} {T c : ℝ} {X : ℤ → ℝ}

theorem logarithm_sum (hr : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c) :
    Summable (logarithm X c) := (all_sum hr ht hi).prod_symm.prod

theorem ct_single (f : ℤ → ℝ) (k : ℤ) :
    ct f (point.shift (-k)).mass = f k := by
  rw [ct,conv,tsum_eq_single k]
  · simp [shift,point]
  intro i hi
  simp [shift,point,show -i+k ≠ 0 by omega]

theorem ct_translate {f : ℤ → ℝ} (hf : Summable f) (p : IntegerLaw) (k : ℤ) :
    ct f (p.plus (point.shift (-k))).mass = conv f p.mass k := by
  have he := ct_assoc hf p.probability.summable (point.shift (-k)).probability.summable
  exact he.symm.trans (ct_single _ _)

theorem restricted_single (p : IntegerLaw) (k : ℤ) :
    p.restricted (point.shift (-k)) = D p.mass k :=
  (ct_restricted _ _).symm.trans (ct_single _ _)

theorem Family.ct_sum_left {F : ℤ → ℤ → ℝ} (h : Family F)
    {f : ℤ → ℝ} (hf : Summable f) :
    HasSum (fun i => ct (F i) f) (ct (fun k => ∑' i, F i k) f) := by
  rw [ct_swap]
  exact (h.test_sum hf fun k => (h.at_index k).hasSum).congr_fun fun i => ct_swap _ _

theorem D_poles (hr : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c) :
    conv (logarithm X c) (hr.poles ht hi).mass = D (hr.poles ht hi).mass := by
  funext k
  let p := hr.poles ht hi
  let q := point.shift (-k)
  have he : Family (tail X c) := all_sum hr ht hi
  rw [← ct_translate (logarithm_sum hr ht hi)]
  refine (he.ct_sum_left (p.plus q).probability.summable).unique ?_
  rw [← restricted_single]
  exact forward_label hr ht hi q

theorem D_bits (hr : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c) :
    conv (logarithm X c) (twist (hr.bits ht c).mass) = -D (twist (hr.bits ht c).mass) := by
  funext k
  let p := hr.bits ht c
  let q := point.shift (-k)
  have hl := logarithm_sum hr ht hi
  have he : Family (fun i => twist (tail X c i)) := by
    refine Summable.of_norm_bounded (all_sum hr ht hi).abs fun z => ?_
    simp [twist]
  have heq : twist (logarithm X c) = fun j => ∑' i, twist (tail X c i) j := by
    funext j
    simp only [twist,logarithm,tsum_mul_left]
  have hb : conv (twist (logarithm X c)) p.mass k = -D p.mass k := by
    rw [← ct_translate (twist_sum hl),heq,← restricted_single]
    refine (he.ct_sum_left (p.plus q).probability.summable).unique ?_
    simpa only [neg_one_mul] using backward_label hr ht hi q
  rw [D_twist,← twist_twice (conv _ _),twist_conv,twist_twice]
  change twist (conv (twist (logarithm X c)) p.mass) k = -twist (D p.mass) k
  rw [twist,hb,twist,mul_neg]

theorem D_base (hr : OrderedLift n T X) (ht : 0 < T) (hi : Inside X c) :
    conv (logarithm X c) (base (hr.bits ht c)) = -D (base (hr.bits ht c)) := by
  rw [base,conv_smul,D_bits hr ht hi,D_scale,smul_neg]

theorem base_deriv (p : IntegerLaw) : Summable (D (base p)) := by
  rw [base,D_scale,D_twist]
  exact (twist_sum (show Summable (D p.mass) from p.integrable)).mul_left _
end Laurent

end
end HeatKernel.FirstFoot
