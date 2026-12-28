/-
Uniform exponential cost of a nontrivial image on a moving alcove.
-/
import ClassicalGroups.BridgeImage

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Bridge
noncomputable section

open Wronskians Radial
open Lattice (Fiber)

variable {n k : ℕ} {a c t T : ℝ} {x : Vec n}


open ShortTime (cost)

theorem Alcove.midpoint (h : Alcove x) (hn : 0 < n) :
    ∃ r : ℝ, ∀ i, |2*(x i-r)| ≤ 1 := by
  let j : Fin n := ⟨0,hn⟩
  refine ⟨x j-1/2,fun i => ?_⟩
  have he : x i ≤ x j := by
    rcases (show j ≤ i from Nat.zero_le i.val).eq_or_lt with hi|hi
    · simp [hi]
    exact sub_nonneg.mp (h.2 _ _ hi).1
  rw [abs_le]
  constructor <;> linarith [h.diff j i]

theorem pair (k : ℤ) : |(k:ℝ)| ≤ (k:ℝ)^2 := by
  by_cases h : k = 0
  · simp [h]
  nlinarith [sq_abs (k:ℝ),ShortTime.int_one h,sq_nonneg (|(k:ℝ)|-1)]

theorem correction (h : Alcove x) (hn : 0 < n) (v : Fiber n 0) {s : ℝ} (hs : 1 ≤ s) :
    0 ≤ ∑ i, (2*x i*(v.val i:ℝ) + s*(v.val i:ℝ)^2) := by
  obtain ⟨r,hr⟩ := h.midpoint hn
  have he : ∑ i, 2*r*(v.val i:ℝ) = 0 := by
    rw [← mul_sum,← Int.cast_sum,v.property,Int.cast_zero,mul_zero]
  rw [← he,← sub_nonneg,← sum_sub_distrib]
  refine sum_nonneg fun i _ => ?_
  have hu : |2*(x i-r)*(v.val i:ℝ)| ≤ s*(v.val i:ℝ)^2 := by
    rw [abs_mul]
    exact mul_le_mul ((hr i).trans hs) (pair _) (abs_nonneg _) (by linarith)
  linarith only [(abs_le.mp hu).1]

theorem gap (h : Alcove x) (i : Fin n) (k : ℤ) {s : ℝ} (hs : 1 ≤ s) :
    (k:ℝ)^2 ≤ (n:ℝ)^2*(x i+s*k)^2 := by
  by_cases hk : k = 0
  · simp [hk];positivity
  have hn : (1:ℝ) ≤ n := by exact_mod_cast Fin.pos i
  have hh : 1 ≤ |(k:ℝ)| := by nlinarith [ShortTime.int_one hk,sq_abs (k:ℝ),abs_nonneg (k:ℝ)]
  have h1 := abs_sub_le (x i+s*k) 0 (x i)
  rw [sub_zero,zero_sub,abs_neg,add_sub_cancel_left,abs_mul,abs_of_pos (by linarith : 0 < s)] at h1
  have he : |(k:ℝ)| ≤ (n:ℝ)*|x i+s*k| := by
    nlinarith [h.bounds i,mul_le_mul_of_nonneg_left h1 (show 0 ≤ (n:ℝ) by linarith),
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (abs_nonneg (k:ℝ)) hs)
        (show 0 ≤ (n:ℝ) by linarith)]
  simpa [mul_pow] using pow_le_pow_left₀ (abs_nonneg _) he 2

theorem separation (h : Alcove x) (hn : 0 < n) (v : Fiber n 0)
    (ht : 0 < t) (hc : 0 ≤ c) (hs : 1 ≤ span a c t) :
    energy a c t v.val x ≤ -cost v.val/((n:ℝ)^2*t) := by
  have he : energy a c t v.val x +
      c*∑ i, (2*x i*(v.val i:ℝ)+span a c t*(v.val i:ℝ)^2) =
      -(∑ i, (x i+span a c t*v.val i)^2)/t := by
    rw [energy,mul_sum,← sum_add_distrib,← sum_neg_distrib,sum_div]
    refine sum_congr rfl fun i _ => ?_
    unfold span
    field_simp
    ring
  have hg := sum_le_sum (s := univ) (fun i _ => gap h i (v.val i) hs)
  rw [← mul_sum] at hg
  have hh := mul_nonneg hc (correction h hn v hs)
  refine (le_add_of_nonneg_right hh).trans (he.trans_le ?_)
  rw [← div_div,div_le_div_iff_of_pos_right ht,le_div_iff₀ (by positivity)]
  unfold cost
  linarith
end
end HeatKernel.FirstFoot.Bridge
