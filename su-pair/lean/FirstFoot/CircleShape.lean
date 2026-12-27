/-
A stronger square estimate via pairing consecutive shifts before summing.
It gives monotonicity in the parameter for ratios of values as well as
for ratios of differences.
-/
import FirstFoot.CircleRatio

open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Circle
noncomputable section

variable {T c x y : ℝ}

theorem factor_half (hc : Valid c) (ht : 0 < T) (j : ℕ) :
    factor c (step T j) < k c (step T j/2) := by
  let d := step T j/2
  have hd : 0 < d := half_pos (step_pos ht j)
  have ha : 1 < cosh d := one_lt_cosh.mpr hd.ne'
  have h1 : 0 < cosh d-c := sub_pos.mpr (hc.2.trans_lt ha)
  have h2 := hc.denom d
  have he : cosh (step T j)+1-2*c^2 = 2*(cosh d-c)*(cosh d+c) := by
    have he' : cosh (step T j) = cosh (2*d) := by rw [show 2*d = step T j by unfold d; ring]
    rw [he', cosh_two_mul, sinh_sq]
    ring
  rw [factor,he]
  change -4*c/(2*(cosh d-c)*(cosh d+c)) < 1/(cosh d+c)
  field_simp
  linarith only [h2]

private theorem shifted_pair {f : ℕ → ℝ} {u : ℝ} (h : HasSum f u) :
    HasSum (fun j : ℕ => f (2*j)+f (2*j+1)) u := by
  have he := (h.summable.comp_injective
    (show Function.Injective (fun j : ℕ => 2*j) from fun _ _ he => by dsimp at he; omega)).hasSum
  have ho := (h.summable.comp_injective
    (show Function.Injective (fun j : ℕ => 2*j+1) from fun _ _ he => by dsimp at he; omega)).hasSum
  rw [h.unique (HasSum.even_add_odd (f := f) he ho)]
  exact he.add ho

theorem factor_mid (hc : Valid c) (ht : 0 < T) (j : ℕ) :
    factor c (step T (2*j)) + factor c (step T (2*j+1)) <
      2*k c (step T j-T) := by
  have h1 := factor_half hc ht (2*j)
  have h2 := factor_half hc ht (2*j+1)
  rw [show step T (2*j)/2 = step T j-T by unfold step; push_cast; ring] at h1
  rw [show step T (2*j+1)/2 = step T j by unfold step; push_cast; ring] at h2
  have h3 := k_strict hc (show 0 ≤ step T j-T by linarith [step_ge ht j])
    (show step T j-T < step T j by linarith)
  linarith

theorem Valid.slope_square (hc : Valid c) (ht : 0 < T) (hx : 0 ≤ x) (hxy : x < y)
    (hy : y ≤ T) :
    (K T c x-K T c y) * K T c x < W T c x-W T c y := by
  have h := hc.strict ht (show x ∈ Icc 0 T from ⟨hx,hxy.le.trans hy⟩)
    ⟨hx.trans hxy.le,hy⟩ hxy
  have hmid := (hc.strict ht).antitoneOn (show y ∈ Icc 0 T from ⟨hx.trans hxy.le,hy⟩)
    (right_mem_Icc.mpr ht.le) hy
  have h1 := shifted_pair (square_sum hc ht x y)
  have h2 := (midpoint_K hc ht).mul_right (K T c x-K T c y)
  have h3 (j : ℕ) :
      factor c (step T (2*j)) * (K T c x-K T c y) +
        factor c (step T (2*j+1)) * (K T c x-K T c y) <
        2*k c (step T j-T) * (K T c x-K T c y) := by
    rw [← add_mul]
    exact mul_lt_mul_of_pos_right (factor_mid hc ht j) (sub_pos.mpr h)
  have he := h1.summable.tsum_lt_tsum (fun j => (h3 j).le) (h3 0) h2.summable
  rw [h1.tsum_eq, h2.tsum_eq] at he
  linarith only [he,mul_le_mul_of_nonneg_right hmid (sub_pos.mpr h).le]

theorem Valid.squares_le (hc : Valid c) (ht : 0 < T) (x : ℝ) : W T c x ≤ K T c x ^ 2 := by
  rw [_root_.sq]
  refine hasSum_le ?_ (hc.square_series ht x) ((hc.sum ht x).mul_left (K T c x))
  intro j
  rw [_root_.sq]
  exact mul_le_mul_of_nonneg_right ((hc.series ht x).le_tsum j fun _ _ => (hc.pos _).le)
    (hc.pos _).le

theorem Valid.weighted_sq (hc : Valid c) (ht : 0 < T) (hx : 0 ≤ x)
    (hxy : x < y) (hy : y ≤ T) :
    K T c x * W T c y < W T c x * K T c y := by
  have hp := hc.slope_square ht hx hxy hy
  have h := hc.strict ht (show x ∈ Icc 0 T from ⟨hx,hxy.le.trans hy⟩)
    ⟨hx.trans hxy.le,hy⟩ hxy
  have he : W T c y ≤ K T c x * K T c y := by
    exact (hc.squares_le ht y).trans (by rw [_root_.sq]; exact mul_le_mul_of_nonneg_right h.le (hc.Kpos ht _).le)
  linarith only [mul_lt_mul_of_pos_right hp (hc.Kpos ht y),
    mul_le_mul_of_nonneg_left he (sub_nonneg.mpr h.le)]

theorem parameter_ratio (ht : 0 < T) (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ T) :
    StrictAntiOn (fun c => K T c x/K T c y) (Ioc (-1) 1) := by
  have h (q : ℝ) (hq : Valid q) := (hq.parameter ht x).div (hq.parameter ht y)
    (hq.Kpos ht y).ne'
  apply strictAntiOn_of_deriv_neg (convex_Ioc _ _)
  · exact fun q hq => (h q hq).continuousAt.continuousWithinAt
  intro q hq
  have hv : Valid q := (show q ∈ Ioc (-1) 1 from interior_subset hq)
  have hd := (h q hv).deriv
  change deriv (fun c => K T c x/K T c y) q = _ at hd
  rw [hd]
  exact div_neg_of_neg_of_pos (by linarith only [hv.weighted_sq ht hx hxy hy])
    (sq_pos_of_pos (hv.Kpos ht _))

theorem Valid.shape (hc : Valid c) (ht : 0 < T) (hx : 0 ≤ x) (hxy : x ≤ y)
    (hy : y ≤ T) :
    K T c y/K T 1 y ≤ K T c x/K T 1 x := by
  rcases hxy.eq_or_lt with he | hl
  · rw [he]
  have hu := (parameter_ratio ht hx hl hy).antitoneOn
    (show c ∈ Ioc (-1) 1 from hc) (show (1:ℝ) ∈ Ioc (-1) 1 from at_one) hc.2
  rw [div_le_div_iff₀ (at_one.Kpos ht _) (hc.Kpos ht _)] at hu
  rw [div_le_div_iff₀ (at_one.Kpos ht _) (at_one.Kpos ht _)]
  linarith only [hu]

end
end HeatKernel.FirstFoot.Circle
