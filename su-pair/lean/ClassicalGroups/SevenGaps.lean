/-
Strict comparison on seven sites by the minimum of the seven positive ratios.
-/
import ClassicalGroups.CubicBarrier

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


theorem Compares.strict {x l r z : ℝ} (h : Compares n t x l r)
    (hx : 0 < x) (hz : 0 < z) (hu : z ≤ 1) (he : z ≤ gap n t / x)
    (hl : z*l ≤ gap (n-1) t) (hr : z*r ≤ gap (n+1) t) :
    z < gap n t / x := by
  rw [lt_div_iff₀ hx]
  exact lt_of_le_of_ne ((le_div_iff₀ hx).mp he) fun e => h z hz hu e.symm hl hr

set_option maxHeartbeats 600000 in
theorem seven {x y u v : ℝ} (hn : 49 ≤ n) (ht : 0 < t)
    (hx : 0 < x) (hy : 0 < y) (hu : 0 < u) (hv : 0 < v)
    (l3 : Compares (n-3) t v 0 u)
    (l2 : Compares (n-2) t u v y)
    (l1 : Compares (n-1) t y u x)
    (m : Compares n t x y y)
    (r1 : Compares (n+1) t y x u)
    (r2 : Compares (n+2) t u y v)
    (r3 : Compares (n+3) t v u 0) :
    x ≤ gap n t ∧ y ≤ gap (n-1) t ∧ y ≤ gap (n+1) t := by
  have pl3 := (gap_range (n := (n-3)) (by omega) ht).1
  have pl2 := (gap_range (n := (n-2)) (by omega) ht).1
  have pl1 := (gap_range (n := (n-1)) (by omega) ht).1
  have pm := (gap_range (n := n) (by omega) ht).1
  have pr1 := (gap_range (n := (n+1)) (by omega) ht).1
  have pr2 := (gap_range (n := (n+2)) (by omega) ht).1
  have pr3 := (gap_range (n := (n+3)) (by omega) ht).1
  let z := min (gap (n-3) t/v) (min (gap (n-2) t/u) (min (gap (n-1) t/y) (min (gap n t/x) (min (gap (n+1) t/y) (min (gap (n+2) t/u) (gap (n+3) t/v))))))
  have hz : 0 < z := by
    simp only [z,lt_min_iff]
    exact ⟨div_pos pl3 hv,div_pos pl2 hu,div_pos pl1 hy,div_pos pm hx,div_pos pr1 hy,div_pos pr2 hu,div_pos pr3 hv⟩
  have bounds : z ≤ z := le_rfl
  conv_rhs at bounds => unfold z
  simp only [le_min_iff] at bounds
  obtain ⟨bl3,bl2,bl1,bm,br1,br2,br3⟩ := bounds
  have el3 := (le_div_iff₀ hv).mp bl3
  have el2 := (le_div_iff₀ hu).mp bl2
  have el1 := (le_div_iff₀ hy).mp bl1
  have em := (le_div_iff₀ hx).mp bm
  have er1 := (le_div_iff₀ hy).mp br1
  have er2 := (le_div_iff₀ hu).mp br2
  have er3 := (le_div_iff₀ hv).mp br3
  have a0 : z*0 ≤ gap (n-4) t := by simpa using (gap_range (n:=n-4) (by omega) ht).1.le
  have b0 : z*0 ≤ gap (n+4) t := by simpa using (gap_range (n:=n+4) (by omega) ht).1.le
  have h1 : 1 ≤ z := by
    by_contra! h
    suffices z < z from (lt_irrefl _ this)
    conv_rhs => unfold z
    simp only [lt_min_iff]
    refine ⟨l3.strict hv hz h.le bl3 ?_ ?_,
      l2.strict hu hz h.le bl2 ?_ ?_,
      l1.strict hy hz h.le bl1 ?_ ?_,
      m.strict hx hz h.le bm ?_ ?_,
      r1.strict hy hz h.le br1 ?_ ?_,
      r2.strict hu hz h.le br2 ?_ ?_,
      r3.strict hv hz h.le br3 ?_ ?_⟩
    · rw [show (n-3)-1 = n-4 by omega];exact a0
    · rw [show (n-3)+1 = (n-2) by omega];exact el2
    · rw [show (n-2)-1 = (n-3) by omega];exact el3
    · rw [show (n-2)+1 = (n-1) by omega];exact el1
    · rw [show (n-1)-1 = (n-2) by omega];exact el2
    · rw [show (n-1)+1 = n by omega];exact em
    · rw [show n-1 = (n-1) by omega];exact el1
    · rw [show n+1 = (n+1) by omega];exact er1
    · rw [show (n+1)-1 = n by omega];exact em
    · rw [show (n+1)+1 = (n+2) by omega];exact er2
    · rw [show (n+2)-1 = (n+1) by omega];exact er1
    · rw [show (n+2)+1 = (n+3) by omega];exact er3
    · rw [show (n+3)-1 = (n+2) by omega];exact er2
    · rw [show (n+3)+1 = n+4 by omega];exact b0
  exact ⟨(le_mul_of_one_le_left hx.le h1).trans em,
    (le_mul_of_one_le_left hy.le h1).trans el1,(le_mul_of_one_le_left hy.le h1).trans er1⟩
end
end HeatKernel.FirstFoot.Ensemble
