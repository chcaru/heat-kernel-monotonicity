/-
The actual kernel in Section 5, parameterized by c = cos θ.
Convergence through real exponential bounds, including the summability
needed when subtracting two shifted logarithmic derivatives.
-/
import FirstFoot.Periodize
import FirstFoot.Pointwise
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.Normed.Group.FunctionSeries

open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Circle
noncomputable section

def Valid (c : ℝ) : Prop := -1 < c ∧ c ≤ 1
theorem at_one : Valid 1 := by unfold Valid; norm_num
theorem at_zero : Valid 0 := by unfold Valid; norm_num

def k (c x : ℝ) := 1/(cosh x + c)
def h (c x : ℝ) := sinh x * k c x
def K (T c x : ℝ) := wrapped T (k c) x
def W (T c x : ℝ) := ∑' j : ℤ, k c (x+j*(2*T)) ^ 2

variable {T p q c : ℝ}

theorem Valid.denom (hc : Valid c) (x : ℝ) : 0 < cosh x + c := by
  linarith only [hc.1, one_le_cosh x]

theorem Valid.pos (hc : Valid c) (x : ℝ) : 0 < k c x :=
  one_div_pos.mpr (hc.denom x)

@[simp] theorem k_neg (c x : ℝ) : k c (-x) = k c x := by simp [k]

theorem k_one (x : ℝ) : k 1 x = lineKernel x := by rw [k,lineKernel,add_comm]

theorem Valid.bound (hc : Valid c) (x : ℝ) :
    k c x ≤ 2/(1+c)*k 1 x := by
  have h0 : 0 < 1+c := by linarith only [hc.1]
  have h1 := hc.denom x
  have h2 := at_one.denom x
  unfold k
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hc.2) (sub_nonneg.mpr (one_le_cosh x))]

theorem k_exp (x : ℝ) : k 1 x ≤ 2*exp (-x) := by
  rw [k, exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (at_one.denom x) (exp_pos x)]
  rw [cosh_eq]
  linarith only [exp_pos (-x)]

theorem Valid.nat_summable (hc : Valid c) (ht : 0 < T) (x : ℝ) :
    Summable fun j : ℕ => k c (x+j*(2*T)) := by
  have hg := summable_geometric_of_lt_one (exp_pos (-(2*T))).le
    (exp_lt_one_iff.mpr (by linarith))
  refine Summable.of_nonneg_of_le (fun j => (hc.pos _).le) ?_
    (hg.mul_left (2/(1+c)*(2*exp (-x))))
  intro j
  have hc' : 0 < 1+c := by linarith only [hc.1]
  refine (hc.bound _).trans ((mul_le_mul_of_nonneg_left (k_exp _) (by positivity)).trans ?_)
  rw [← exp_nat_mul, neg_add, ← mul_neg, exp_add]
  apply le_of_eq
  ring

theorem Valid.series (hc : Valid c) (ht : 0 < T) (x : ℝ) :
    Summable fun j : ℤ => k c (x+j*(2*T)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · simpa only [Int.cast_natCast] using hc.nat_summable ht x
  · refine (hc.nat_summable ht (-x)).congr fun j => ?_
    rw [Int.cast_neg, Int.cast_natCast, ← k_neg c (-x+↑j*(2*T))]
    congr 1
    ring

theorem Valid.sum (hc : Valid c) (ht : 0 < T) (x : ℝ) :
    HasSum (fun j : ℤ => k c (x+j*(2*T))) (K T c x) :=
  (hc.series ht x).hasSum

theorem Valid.Kpos (hc : Valid c) (ht : 0 < T) (x : ℝ) : 0 < K T c x :=
  (hc.pos _).trans_le ((hc.series ht x).le_tsum 0 fun _ _ => (hc.pos _).le)

theorem Valid.square_series (hc : Valid c) (ht : 0 < T) (x : ℝ) :
    HasSum (fun j : ℤ => k c (x+j*(2*T)) ^ 2) (W T c x) := by
  apply Summable.hasSum
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ ((hc.series ht x).mul_left (k c 0))
  intro j
  rw [sq]
  apply mul_le_mul_of_nonneg_right _ (hc.pos _).le
  exact one_div_le_one_div_of_le (hc.denom 0)
    (add_le_add (by rw [cosh_zero]; exact one_le_cosh _) le_rfl)

theorem K_even (T c x : ℝ) : K T c (-x) = K T c x := by
  unfold K wrapped
  rw [← (Equiv.neg ℤ).tsum_eq (fun j : ℤ => k c (-x+j*(2*T)))]
  refine tsum_congr fun j => ?_
  change k c (-x+↑(-j)*(2*T)) = _
  rw [Int.cast_neg, show -x + -(j:ℝ)*(2*T) = -(x+j*(2*T)) by ring, k_neg]

theorem K_reflect (T c x : ℝ) : K T c (2*T-x) = K T c x := by
  rw [show 2*T-x = -x+2*T by ring, ← K_even T c x]
  exact wrapped_shift (k c) T (-x)

theorem Valid.continuous (hc : Valid c) (ht : 0 < T) (x : ℝ) :
    ContinuousOn (fun q => K T q x) (Icc c 1) := by
  refine continuousOn_tsum (f := fun (j : ℤ) q => k q (x+j*(2*T))) ?_ (hc.series ht x) ?_
  · intro j
    exact continuousOn_const.div (continuousOn_const.add continuousOn_id)
      fun q hq => (Valid.denom ⟨hc.1.trans_le hq.1,hq.2⟩ _).ne'
  · intro j q hq
    have h : Valid q := ⟨hc.1.trans_le hq.1,hq.2⟩
    rw [Real.norm_eq_abs, abs_of_pos (h.pos _)]
    exact one_div_le_one_div_of_le (hc.denom _) (add_le_add le_rfl hq.1)

@[simp] theorem h_neg (c x : ℝ) : h c (-x) = -h c x := by
  simp [h]

theorem Valid.h_nat (hc : Valid c) (ht : 0 < T) (x : ℝ) :
    Summable fun j : ℕ => h c (x+j*(2*T))-1 := by
  refine Summable.of_norm_bounded ((hc.nat_summable ht x).mul_left (exp (-x) + 1)) ?_
  intro j
  let z := x+j*(2*T)
  have hz : x ≤ z := le_add_of_nonneg_right (by positivity)
  have he : h c z-1 = (-exp (-z)-c) * k c z := by
    rw [← cosh_sub_sinh, h, k]
    have := hc.denom z
    field_simp
    ring
  rw [Real.norm_eq_abs, he, abs_mul, abs_of_pos (hc.pos z)]
  refine mul_le_mul_of_nonneg_right ?_ (hc.pos _).le
  exact abs_le.mpr (by constructor <;>
    linarith only [exp_pos (-z), exp_pos (-x), exp_le_exp.mpr (neg_le_neg hz), hc.1, hc.2])

theorem Valid.h_diff (hc : Valid c) (ht : 0 < T) (x y : ℝ) :
    Summable fun j : ℤ => h c (x+j*(2*T))-h c (y+j*(2*T)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · refine ((hc.h_nat ht x).sub (hc.h_nat ht y)).congr fun j => ?_
    simp
  · refine ((hc.h_nat ht (-y)).sub (hc.h_nat ht (-x))).congr fun j => ?_
    rw [Int.cast_neg, Int.cast_natCast,
      show x + -(j:ℝ)*(2*T) = -(-x+j*(2*T)) by ring,
      show y + -(j:ℝ)*(2*T) = -(-y+j*(2*T)) by ring,
      h_neg, h_neg]
    ring

end
end HeatKernel.FirstFoot.Circle
