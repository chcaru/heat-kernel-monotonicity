/-
The full periodic force lies below its first term on the positive period.
-/
import FirstFoot.CoolCompare

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Cooling

variable {n : ℕ} {T x d : ℝ} {X F : ℤ → ℝ}

theorem image_pair (ha : 0 < x) (hb : x < 2*T) (k : ℤ) (hk : 0 < k) :
    images T x k + images T x (-k) ≤ 0 := by
  have hn : (1:ℝ) ≤ k := by exact_mod_cast (show (1:ℤ) ≤ k by omega)
  have hp := mul_le_mul_of_nonneg_right hn (ha.trans hb).le
  rw [images,images,Int.cast_neg,neg_mul,show x+-(k*(2*T)) = -(k*(2*T)-x) by ring,
    force_neg,← sub_eq_add_neg,sub_nonpos]
  apply force_anti <;> first | linarith | (rw [Set.mem_Ioi]; linarith)

theorem wrapped_le (ha : 0 < x) (hb : x < 2*T) (hs : Summable (images T x)) :
    wrapped T force x ≤ force x := by
  have hp (k : ℤ) :
      images T x k + images T x (-k) ≤ (if k = 0 then 2*force x else 0) := by
    rcases lt_trichotomy k 0 with hk|rfl|hk
    · rw [if_neg hk.ne,add_comm]
      simpa only [neg_neg] using image_pair ha hb (-k) (neg_pos.mpr hk)
    · simp [images,two_mul]
    rw [if_neg hk.ne']
    exact image_pair ha hb k hk
  have he := hasSum_le hp (hs.hasSum.add ((Equiv.neg ℤ).hasSum_iff.mpr hs.hasSum))
    (hasSum_ite_eq 0 (2*force x))
  change (∑' j, images T x j) ≤ _
  linarith only [he]

theorem Row.point (h : Row n T X F) (hd : 0 < d) (hs : Separated X d)
    {i j : ℕ} (hi : i ∈ range n) (hj : j ∈ range n) :
    wrapped T force (X j-X i) ≤ force d := by
  have hl {l : ℤ} (ha : (i:ℤ) < l) (hb : l < i+n) :
      wrapped T force (X l-X i) ≤ force d := by
    obtain ⟨hp,hq⟩ := h.distance ha hb
    refine (wrapped_le hp hq (h.series i l)).trans (force_anti hd hp ?_)
    have hh : (i:ℝ)+1 ≤ l := by exact_mod_cast (show (i:ℤ)+1 ≤ l by omega)
    exact (le_mul_of_one_le_left hd.le (by push_cast; linarith only [hh])).trans (hs _ _ ha.le)
  rw [mem_range] at hi hj
  rcases lt_trichotomy i j with he|rfl|he
  · exact hl (by omega) (by omega)
  · have hz := wrapped_neg forceInteraction T 0
    rw [neg_zero] at hz
    rw [sub_self]
    linarith only [hz, force_pos hd]
  have he' := hl (l := (j:ℤ)+n) (by omega) (by omega)
  rwa [h.shift,add_sub_right_comm,wrapped_shift] at he'

theorem Row.abs_force (h : Row n T X F) (hd : 0 < d) (hs : Separated X d)
    {i : ℕ} (hi : i ∈ range n) : |F i| ≤ n*force d := by
  have hu (j : ℕ) (hj : j ∈ range n) : |wrapped T force (X j-X i)| ≤ force d := by
    refine abs_le.mpr ⟨?_,h.point hd hs hi hj⟩
    rw [← neg_sub (X i),wrapped_neg forceInteraction]
    exact neg_le_neg (h.point hd hs hj hi)
  rw [← h.arranged]
  apply (abs_sum_le_sum_abs _ _).trans
  simpa using sum_le_sum hu

end Cooling

end
end HeatKernel.FirstFoot
