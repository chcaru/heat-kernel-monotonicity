/-
From a reflected order of centers to the total acceleration of a block
and the sign of the correction from the logarithmic derivative.
-/
import FirstFoot.Periodize

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {n i j : ℕ} {T s : ℝ} {X H : ℤ → ℝ} {K : ℝ → ℝ}

theorem wrapped_anti (hk : Interaction K) (ht : 0 < 2*T) {x y : ℝ}
    (hx : 0 < x) (hy : y < 2*T) (hxy : x ≤ y)
    (hxs : Summable fun k : ℤ => K (x+k*(2*T)))
    (hys : Summable fun k : ℤ => K (y+k*(2*T))) :
    wrapped T K y ≤ wrapped T K x := by
  refine hys.tsum_le_tsum (fun k => ?_) hxs
  rcases le_or_gt 0 k with h | h
  · have hp : 0 ≤ k*(2*T) := mul_nonneg (by exact_mod_cast h) ht.le
    exact hk.anti (show 0 < x+k*(2*T) by linarith) (show 0 < y+k*(2*T) by linarith)
      (by linarith)
  · have h1 : (k:ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
    have hp := mul_le_mul_of_nonneg_right h1 ht.le
    have ha := hk.anti (show 0 < -(y+k*(2*T)) by linarith)
      (show 0 < -(x+k*(2*T)) by linarith) (by linarith)
    rwa [hk.odd, hk.odd, neg_le_neg_iff] at ha

theorem reflected_sum (f : ℕ → ℝ) (i j : ℕ) :
    ∑ k ∈ Ico i j, f (i+j-1-k) = ∑ k ∈ Ico i j, f k := by
  refine sum_bij' (fun k _ => i+j-1-k) (fun k _ => i+j-1-k)
    (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_) (fun k hk => ?_) (fun k hk => rfl)
  all_goals simp only [mem_Ico] at *; omega

/-- The centers in the initial block dominate (s = 1), or are dominated
by (s = -1), those in its complement. The whole block [i,j) has
reflection index i+j-1 and its translated complement has index i+j+n-1. -/
def BlockOrder (n : ℕ) (X : ℤ → ℝ) (i j : ℕ) (s : ℝ) : Prop :=
  ∀ k ∈ Ico i j, ∀ l ∈ Ico j (i+n),
    s*(X l + X ((i:ℤ)+j-1-l) - (X k + X ((i:ℤ)+j-1-k))) ≤ 0

namespace Field

theorem internal (h : Interaction K) (T : ℝ) (X : ℤ → ℝ) (I : Finset ℕ) :
    ∑ k ∈ I, ∑ l ∈ I, wrapped T K (X l-X k) = 0 := by
  let J := fun k l : ℕ => wrapped T K (X l-X k)
  have he : ∑ k ∈ I, ∑ l ∈ I, J k l = -(∑ k ∈ I, ∑ l ∈ I, J k l) := by
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun l _ => by
      unfold J
      rw [← wrapped_neg h, neg_sub]
  change ∑ k ∈ I, ∑ l ∈ I, J k l = 0
  linarith

theorem across (h : Field K X H) (hk : Interaction K) (hr : PeriodRow n T X)
    (hij : i ≤ j) (hj : j ≤ i+n) :
    ∑ k ∈ Ico i j, H k =
      ∑ k ∈ Ico i j, ∑ l ∈ Ico j (i+n), wrapped T K (X l-X k) := by
  conv_lhs =>
    arg 2; ext k
    rw [← h.arranged hr k i, ← sum_Ico_consecutive _ hij hj]
  rw [sum_add_distrib, internal hk, zero_add]

theorem total (h : Field K X H) (hk : Interaction K) (hr : PeriodRow n T X) :
    ∑ k ∈ range n, H k = 0 := by
  rw [range_eq_Ico, h.across hk hr (Nat.zero_le _) (by omega)]
  simp

theorem compare (h : Field K X H) (hk : Interaction K) (hr : PeriodRow n T X)
    {k l k' l' : ℤ}
    (hkl : k < l) (hper : l < k+n) (hkl' : k' < l') (hper' : l' < k'+n)
    (hc : s*(X l + X (l'-n) - (X k + X k')) ≤ 0) :
    0 ≤ s*(wrapped T K (X l-X k) + wrapped T K (X l'-X k')) := by
  have hy : X k' - X (l'-n) < 2*T := by
    rw [hr.shift_sub]
    linarith only [hr.strict hkl']
  have hy0 := sub_pos.mpr (hr.strict (show l'-n < k' by omega))
  have hx := sub_pos.mpr (hr.strict hkl)
  have hx' : X l-X k < 2*T := by
    have := hr.strict hper
    rw [hr.shift] at this
    linarith
  have he : wrapped T K (X l'-X k') = -wrapped T K (X k'-X (l'-n)) := by
    rw [← wrapped_neg hk, neg_sub, hr.shift_sub,
      show X l'-2*T-X k' = X l'-X k'-(2*T) by ring,
      ← wrapped_shift K T (X l'-X k'-(2*T)), sub_add_cancel]
  rw [he, ← sub_eq_add_neg]
  rcases lt_trichotomy 0 s with hs|hs|hs
  · have hd := nonpos_of_mul_nonpos_right hc hs
    exact mul_nonneg hs.le (sub_nonneg.mpr (wrapped_anti hk hr.period_pos hx hy (by linarith)
      (h.series hr k l) (h.series hr (l'-n) k')))
  · simp [← hs]
  · have hd := nonneg_of_mul_nonpos_right hc hs
    exact mul_nonneg_of_nonpos_of_nonpos hs.le (sub_nonpos.mpr
      (wrapped_anti hk hr.period_pos hy0 hx' (by linarith)
        (h.series hr (l'-n) k') (h.series hr k l)))

/-- A block comparison for either orientation and either parity. -/
theorem block (h : Field K X H) (hk : Interaction K) (hr : PeriodRow n T X)
    (hij : i ≤ j) (hj : j ≤ i+n) (hb : BlockOrder n X i j s) :
    0 ≤ s * ∑ k ∈ Ico i j, H k := by
  let J := fun k l : ℕ => wrapped T K (X l-X k)
  have hd : 0 ≤ ∑ k ∈ Ico i j, ∑ l ∈ Ico j (i+n),
      s*(J k l + J (i+j-1-k) (j+(i+n)-1-l)) := by
    refine sum_nonneg fun k hk' => sum_nonneg fun l hl => ?_
    have h1 := mem_Ico.mp hk'
    have h2 := mem_Ico.mp hl
    refine h.compare hk hr (by omega) (by omega) (by omega) (by omega) ?_
    rw [show (↑(j+(i+n)-1-l:ℕ):ℤ)-n = i+j-1-l by omega,
        show (↑(i+j-1-k:ℕ):ℤ) = i+j-1-k by omega]
    exact hb k hk' l hl
  simp only [← mul_sum, sum_add_distrib, reflected_sum] at hd
  rw [reflected_sum (fun k => ∑ l ∈ Ico j (i+n), J k l) i j] at hd
  rw [h.across hk hr hij hj]
  change 0 ≤ s * ∑ k ∈ Ico i j, ∑ l ∈ Ico j (i+n), J k l
  linarith only [hd]

end Field

end
end HeatKernel.FirstFoot
