/-
The short-time obstruction and its sole possible cancellation for B and D.
-/
import PolarHeat.TripleTotals

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


lemma Chart.pairs (h : Chart r f) (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k) :
    (∑ i, ∑ l, if i = l then 0 else pair (slopeTest (point f j k) (direction f j k))
        (rescale r (f i)) (rescale r (f l))) = 4*((n:ℝ)-3)*tripod := by
  obtain ⟨ha,hb⟩ := weight_sums hj hk he
  rw [← sum_pairs _ _ (h.single hj hk he) ha hb]
  refine sum_congr rfl fun i _ => sum_congr rfl fun l _ => ?_
  split
  · rfl
  next hil =>
    have hi := h.three hj hk he i
    have hl := h.three hj hk he l
    exact correction hi.1 hl.1 fun ei el => hil ((hi.2.mp ei).trans (hl.2.mp el).symm)

lemma Data.slope (d : Data r s 0 m f R L) (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k) :
    ampSlope R (point f j k) (direction f j k) = (2*m*((n:ℝ)-3)+s)/2 * tripod := by
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [slope_sum,d.rows _ (slope_even _ _),zero_mul,add_zero]
  simp only [Function.comp_apply,d.pairs hj hk he]
  have ht := d.toChart.single hj hk he
  unfold singleSlope at ht
  rw [ht]
  ring

theorem Data.cancellation (d : Data r s 0 m f R L) (hn : 2 ≤ n)
    (hd : n = 3 → 0 < s) (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k)
    (hz : ampSlope R (point f j k) (direction f j k) = 0) :
    n = 2 ∧ s = 2*m := by
  rw [d.slope hj hk he] at hz
  have ht : tripod ≠ 0 := third_sign.ne
  have hv := (mul_eq_zero.mp hz).resolve_right ht
  by_cases h : n = 2
  · subst n
    norm_num at hv
    exact ⟨rfl,by linarith⟩
  by_cases e : n = 3
  · have hs := hd e
    subst n
    norm_num at hv
    linarith
  have hr : 4 ≤ (n:ℝ) := by exact_mod_cast (show 4 ≤ n by omega)
  have hm := d.middle
  nlinarith [d.short]
end
end PolarHeat.ClassicalType
