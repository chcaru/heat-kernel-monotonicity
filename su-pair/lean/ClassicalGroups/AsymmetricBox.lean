/-
Bounding frequency rates on a closed time strip and a finite range of sizes.
-/
import ClassicalGroups.OneSided

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


open RatPoint

structure Strip where
  L : ℕ
  R : ℕ
  lo : RatPoint
  hi : RatPoint

structure Strip.Holds (F : Strip) (n : ℕ) (t : ℝ) : Prop where
  left : F.L ≤ n
  right : n ≤ F.R
  least : 2 ≤ F.L
  pos : 0 < t
  lower : F.lo.value ≤ n*t
  upper : n*t ≤ F.hi.value

namespace Strip
variable {F : Strip} {j k d : ℕ}

def goodAt (s : Site) (k d m : ℕ) (F : Strip) :=
  (s.a*F.hi*((↑m:RatPoint)+↑k-↑d)).le (fixed 9869000*↑m) &&
  (fixed 9870000*↑m).le (s.A*F.lo*((↑m:RatPoint)+↑k-↑d))

theorem affine {x y l u n : ℝ} (hl : l ≤ n) (hu : n ≤ u)
    (h1 : x*l+y ≤ 0) (h2 : x*u+y ≤ 0) : x*n+y ≤ 0 := by
  rcases le_total x 0 with h|h
  · exact (add_le_add_left (mul_le_mul_of_nonpos_left hl h) _).trans h1
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hu h) _).trans h2

variable {s : Site}

theorem at_bound (h : Holds F n t) (hj : 0 < j) (he : j+d = n+k)
    (hl : goodAt s k d F.L F = true) (hu : goodAt s k d F.R F = true)
    (ha : 0 ≤ s.a.value) (hA : 0 ≤ s.A.value) :
    s.a.value ≤ rate j t ∧ rate j t ≤ s.A.value := by
  simp only [goodAt,Bool.and_eq_true,le_true,value_mul,value_add,value_sub,value_nat,
    fixed_eq] at hl hu
  have hn : 0 < n := by have := h.left;have := h.least;omega
  have hL : (F.L:ℝ) ≤ n := by exact_mod_cast h.left
  have hR : (n:ℝ) ≤ F.R := by exact_mod_cast h.right
  have hh : (n:ℝ)+k-d = j := by rw [← Nat.cast_add,← he,Nat.cast_add,add_sub_cancel_right]
  have lo : s.a.value*F.hi.value*((n:ℝ)+k-d) ≤ 9.869*n := by
    have H := affine (x:=s.a.value*F.hi.value-9.869)
      (y:=s.a.value*F.hi.value*((k:ℝ)-d)) hL hR (by linarith [hl.1]) (by linarith [hu.1])
    linarith only [H]
  have hi : 9.87*n ≤ s.A.value*F.lo.value*((n:ℝ)+k-d) := by
    have H := affine (x:=9.87-s.A.value*F.lo.value)
      (y:=-s.A.value*F.lo.value*((k:ℝ)-d)) hL hR (by linarith [hl.2]) (by linarith [hu.2])
    linarith only [H]
  rw [hh] at lo hi
  have ht := h.pos
  rw [rate,le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor
  · apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < n)
    linarith only [lo,mul_le_mul_of_nonneg_left h.upper (show 0 ≤ s.a.value*j by positivity),
      mul_le_mul_of_nonneg_right pi_sq_range.1 (Nat.cast_nonneg (α:=ℝ) n)]
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < n)
  linarith only [hi,mul_le_mul_of_nonneg_left h.lower (show 0 ≤ s.A.value*j by positivity),
    mul_le_mul_of_nonneg_right pi_sq_range.2 (Nat.cast_nonneg (α:=ℝ) n)]

end Strip
end
end HeatKernel.FirstFoot.Ensemble
