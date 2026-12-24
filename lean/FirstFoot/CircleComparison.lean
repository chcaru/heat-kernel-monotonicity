/-
Strict circle-to-line comparison for all admissible parameters. The mixed
addition identity gives injectivity, then a bound by the endpoint ratio.
-/
import FirstFoot.CircleDescent

open Real Set Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Circle
noncomputable section

variable {T c x y z : ℝ}

theorem Valid.sep (hc : Valid c) (ht : 0 < T)
    (hx : 0 ≤ x) (hxy : x < y) (hy : y ≤ T) : K T c x ≠ K T c y := by
  have hs := (compared ht).strict (show x ∈ Icc 0 T from ⟨hx,hxy.le.trans hy⟩)
    ⟨hx.trans hxy.le,hy⟩ hxy
  rcases hc.2.eq_or_lt with he | hlt
  · subst c
    exact hs.ne'
  intro he
  have h := mixed hc hlt ht x y
  rw [he] at h
  have hp : 0 < K T c y + K T (-c) 0 := add_pos (hc.Kpos ht _) ((hc.flip hlt).Kpos ht _)
  exact hs.ne' (sub_right_injective (mul_right_cancel₀ hp.ne' h))

theorem Valid.strict (hc : Valid c) (ht : 0 < T) :
    StrictAntiOn (K T c) (Icc 0 T) := by
  intro x hx y hy hxy
  by_contra! hn
  have hs := (compared ht).strict hx hy hxy
  have hf := (hc.continuous ht x).sub (hc.continuous ht y)
  obtain ⟨q,hq,h⟩ := intermediate_value_Icc hc.2 hf
    (show (0:ℝ) ∈ Icc (K T c x-K T c y) (K T 1 x-K T 1 y) from
      ⟨sub_nonpos.mpr hn, sub_nonneg.mpr hs.le⟩)
  have hq' : Valid q := ⟨hc.1.trans_le hq.1, hq.2⟩
  exact hq'.sep ht hx.1 hxy hy.2 (sub_eq_zero.mp h)

theorem factor_lt (hc : Valid c) (ht : 0 < T) (j : ℕ) :
    factor c (step T j) < 4*k c (step T j-T) := by
  have ha := one_lt_cosh.mpr (step_pos ht j).ne'
  have hd : 0 < cosh (step T j)+1-2*c^2 := by linarith only [ha,hc.sq]
  unfold factor
  rcases le_total 0 c with h | h
  · exact lt_of_le_of_lt (div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le)
      (mul_pos (by norm_num) (hc.pos _))
  have hz : cosh (step T j-T) ≤ cosh (step T j) := by
    have hp := step_ge ht j
    rw [cosh_le_cosh, abs_of_pos (by linarith : 0 < step T j-T), abs_of_pos (step_pos ht j)]
    linarith
  have he : cosh (step T j-T)+c ≤ cosh (step T j)+1-2*c^2 := by
    linarith only [hz, mul_nonneg (show 0 ≤ 1+c by linarith only [hc.1])
      (show 0 ≤ 1-2*c by linarith)]
  rw [k, ← mul_div_assoc, mul_one]
  exact lt_of_lt_of_le (div_lt_div_of_pos_right (by linarith only [hc.1] : -4*c < 4) hd)
    (div_le_div_of_nonneg_left (by norm_num) (hc.denom _) he)

theorem Valid.square_gap (hc : Valid c) (ht : 0 < T) (hx : 0 ≤ x) (hxy : x < y)
    (hy : y ≤ T) : (K T c x-K T c y)^2 < W T c x-W T c y := by
  have h := hc.strict ht (show x ∈ Icc 0 T from ⟨hx,hxy.le.trans hy⟩)
    ⟨hx.trans hxy.le,hy⟩ hxy
  have hmid := (hc.strict ht).antitoneOn (show y ∈ Icc 0 T from ⟨hx.trans hxy.le,hy⟩)
    (right_mem_Icc.mpr ht.le) hy
  have h1 := square_sum hc ht x y
  have h2 : HasSum (fun j => 4*k c (step T j-T)*(K T c x-K T c y))
      (2*K T c T*(K T c x-K T c y)) :=
    (((midpoint_K hc ht).mul_left 2).mul_right _).congr_fun fun j => by ring
  have h3 (j : ℕ) := mul_lt_mul_of_pos_right (factor_lt hc ht j) (sub_pos.mpr h)
  have he := h1.summable.tsum_lt_tsum (fun j => (h3 j).le) (h3 0) h2.summable
  rw [h1.tsum_eq, h2.tsum_eq] at he
  linarith only [he,mul_le_mul_of_nonneg_right hmid (sub_pos.mpr h).le]

theorem Valid.squares (hc : Valid c) (ht : 0 < T) :
    StrictAntiOn (W T c) (Icc 0 T) := by
  intro x hx y hy hxy
  exact sub_pos.mp ((sq_nonneg _).trans_lt (hc.square_gap ht hx.1 hxy hy.2))

theorem Valid.to_endpoint (hc : Valid c) (ht : 0 < T)
    (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ T) :
    (K T c y-K T c z)/(K T c x-K T c y) ≤ (K T 1 y-K T 1 z)/(K T 1 x-K T 1 y) := by
  rcases hc.2.eq_or_lt with he | hlt
  · subst c
    exact le_rfl
  have hx' : x ∈ Icc 0 T := ⟨hx,(hxy.trans hyz).le.trans hz⟩
  have hy' : y ∈ Icc 0 T := ⟨hx.trans hxy.le,hyz.le.trans hz⟩
  have hz' : z ∈ Icc 0 T := ⟨hx.trans (hxy.trans hyz).le,hz⟩
  have h1 := sub_pos.mpr (hc.strict ht hx' hy' hxy)
  have h2 := sub_pos.mpr ((compared ht).strict hx' hy' hxy)
  have h3 := sub_pos.mpr ((compared ht).strict hy' hz' hyz)
  have h4 := hc.strict ht hx' hz' (hxy.trans hyz)
  have hp : 0 < K T c x + K T (-c) 0 := add_pos (hc.Kpos ht _) ((hc.flip hlt).Kpos ht _)
  rw [div_le_div_iff₀ h1 h2]
  apply le_of_mul_le_mul_right _ hp
  calc
    _ = (K T 1 y-K T 1 z)*(K T c x-K T c y)*(K T c z+K T (-c) 0) := by
      linear_combination (K T c x-K T c y)*mixed hc hlt ht y z -
        (K T c y-K T c z)*mixed hc hlt ht x y
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add h4.le le_rfl) (mul_pos h3 h1).le

theorem Valid.ratio_lt (hc : Valid c) (ht : 0 < T)
    (hx : 0 ≤ x) (hxy : x < y) (hyz : y < z) (hz : z ≤ T) :
    (K T c y-K T c z)/(K T c x-K T c y) <
    (lineKernel y-lineKernel z)/(lineKernel x-lineKernel y) := by
  refine (hc.to_endpoint ht hx hxy hyz hz).trans_lt ?_
  have h := (compared ht).slopes _ _ _ hx hxy hyz hz
  have hu := (compared ht).strict (show x ∈ Icc 0 T from ⟨hx,(hxy.trans hyz).le.trans hz⟩)
    ⟨hx.trans hxy.le,hyz.le.trans hz⟩ hxy
  have hv := sub_pos.mpr (k_strict at_one hx hxy)
  rw [sec,sec,div_lt_div_iff₀ (sub_pos.mpr (k_strict at_one (hx.trans hxy.le) hyz)) hv] at h
  simp only [← k_one]
  rw [div_lt_div_iff₀ (sub_pos.mpr hu) hv]
  linarith only [h]

/-- The actual periodized hyperbolic kernel satisfies the interface
used for the weighted block estimate. -/
theorem Valid.kernel (hc : Valid c) (ht : 0 < T) : RatioKernel T (K T c) :=
  ⟨⟨K_even T c,K_reflect T c,(hc.strict ht).antitoneOn⟩, hc.strict ht,
    fun _ _ _ hx hxy hyz hz => (hc.ratio_lt ht hx hxy hyz hz).le⟩

theorem valid_cos {θ : ℝ} (hθ : θ ∈ Ico 0 π) : Valid (cos θ) :=
  ⟨by simpa only [cos_pi] using cos_lt_cos_of_nonneg_of_le_pi hθ.1 le_rfl hθ.2,
    cos_le_one _⟩

end
end HeatKernel.FirstFoot.Circle
