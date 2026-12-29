/-
Ordering the last three row sums of each length subsystem in rank four.
-/
import PolarHeat.TrigDrops

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section



variable {x y u v a b c d i j k : ℝ}


/-- A translated finite drop controls the change of the symmetric sum.
No sign restriction on the smaller offset is necessary. -/
lemma compare_sum (hx : 0 < x) (he : x ≤ a-u) (hv : -a < v)
    (h : v ≤ u) (hu : u < a) (ha : a ≤ 1/2) :
    symSum a u - symSum a v ≤ 2 * (cosec x - cosec (x+(u-v))) := by
  have hm := move_drop hx he (sub_nonneg.mpr h) (by linarith)
  rw [show a-u+(u-v) = a-v by ring] at hm
  exact (sum_drop hv h hu ha).trans (by linarith)

lemma short_row_bound (ha : a ≤ 1/2) (hs : i+j+k < a) (hk : 0 < k)
    (hj : 0 < j) (h : j ≤ i) :
    symSum a i - symSum a j ≤ 2*(cosec (j+k) - cosec (i+k)) := by
  simpa only [show j+k+(i-j) = i+k by ring] using
    compare_sum (a := a) (add_pos hj hk) (by linarith) (by linarith) h (by linarith) ha

lemma long_row_bound (ha : a ≤ 1/2) (hs : i+j+k < a) (hk : 0 < k)
    (hj : 0 < j) (h : j ≤ i) :
    symSum a (i+k-j) - symSum a (j+k-i) ≤ 2*(cosec (2*j) - cosec (2*i)) := by
  simpa only [show 2*j+((i+k-j)-(j+k-i)) = 2*i by ring] using
    compare_sum (a := a) (u := i+k-j) (v := j+k-i) (x := 2*j) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) ha

def rowU (a i j k : ℝ) := -symSum a i - 2*cosec (i+j) - 2*cosec (i+k)
def rowV (a i j k : ℝ) := -4*cosec (2*i) + 2*symSum a (j+k-i)

lemma rowU_order (ha : a ≤ 1/2) (hs : i+j+k < a) (hk : 0 < k)
    (hj : 0 < j) (h : j ≤ i) : rowU a j i k ≤ rowU a i j k := by
  unfold rowU
  rw [add_comm j i]
  linarith [short_row_bound ha hs hk hj h]

lemma rowV_order (ha : a ≤ 1/2) (hs : i+j+k < a) (hk : 0 < k)
    (hj : 0 < j) (h : j ≤ i) : rowV a j i k ≤ rowV a i j k := by
  unfold rowV
  linarith [long_row_bound ha hs hk hj h]

lemma bottom_short (ha : a ≤ 1/2) (hs : b+c+d < a) (hd : 0 < d)
    (hc : d < c) (hb : c ≤ b) :
    0 ≤ 3*(cosec (c-d) - cosec (b-d)) - (cosec (c+d) - cosec (b+d)) -
      (symSum a b - symSum a c) := by
  have h := move_drop (x := c-d) (y := c+d) (u := b-c)
    (by linarith) (by linarith) (by linarith) (by linarith)
  rw [show c-d+(b-c) = b-d by ring,show c+d+(b-c) = b+d by ring] at h
  linarith [short_row_bound ha hs hd (hd.trans hc) hb]

lemma bottom_long (ha : a ≤ 1/2) (hs : b+c+d < a) (hd : 0 < d)
    (hc : d < c) (hb : c ≤ b) :
    0 ≤ 4*(cosec (2*c) - cosec (2*b)) + 4*(symSum a (b+d-c) - symSum a (c+d-b)) := by
  have h : cosec (2*b) ≤ cosec (2*c) := by
    rcases le_total (2*b) (1/2) with h|h
    · exact cosec_anti (by linarith) (by linarith) h
    rw [← reflect_cosec (2*b)]
    exact cosec_anti (by linarith) (by linarith) (by linarith)
  have h' : symSum a (c+d-b) ≤ symSum a (b+d-c) := by
    rcases le_total 0 (c+d-b) with he|he
    · exact sum_mono he (by linarith) (by linarith) ha
    rw [← sum_neg a (c+d-b)]
    exact sum_mono (by linarith) (by linarith) (by linarith) ha
  linarith
end
end PolarHeat.PDE
