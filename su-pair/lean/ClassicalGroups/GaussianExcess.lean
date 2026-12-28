/-
Two one-sided geometric tails and the full translated second-moment bound.
-/
import ClassicalGroups.PointTail

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


variable {b u x : ℝ}

theorem second_step (hb : 5.5 ≤ b) (hx : 1 ≤ x) :
    second b (x+1) ≤ second b x * (1/2) := by
  have he : g b (x+1) ≤ g b x*exp (-b) := by
    rw [g,g,← exp_add,exp_le_exp]
    nlinarith
  have hp : 0 ≤ g b x := (exp_pos _).le
  have hh := he.trans (mul_le_mul_of_nonneg_left (exp_rate hb) hp)
  have h : (x+1)^2 ≤ 4*x^2 := by nlinarith
  unfold second
  linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg x),mul_nonneg hp (sq_nonneg x),
    mul_le_mul_of_nonneg_left h (show 0 ≤ g b (x+1) from (exp_pos _).le)]

theorem excess_outer (hb : 5.5 ≤ b) (hx : 1 ≤ x) (k : ℕ) :
    excess b (x+k) ≤ second b x*(1/2)^k := by
  have h (k : ℕ) : second b (x+k) ≤ second b x*(1/2)^k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ,← add_assoc,pow_succ (1/2:ℝ),← mul_assoc]
      apply le_trans (second_step hb (by linarith [Nat.cast_nonneg (α:=ℝ) k]))
      exact mul_le_mul_of_nonneg_right ih (by norm_num)
  apply le_trans _ (h k)
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num)) (exp_pos _).le

theorem nearest_excess (hb : 5.5 ≤ b) (hu : u ∈ Set.Icc (0:ℝ) (1/2))
    (hs : Summable (fun k : ℤ => excess b (k+u))) :
    (∑' k : ℤ, excess b (k+u)) ≤ 0 := by
  have he := (hasSum_nat_add_iff' 1).mpr hs.hasSum.nat_add_neg_add_one
  simp only [sum_range_one,Int.cast_natCast,Int.cast_neg,Int.cast_add,Int.cast_one,
    Nat.cast_zero,zero_add,Nat.cast_succ] at he
  have hh := (hasSum_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left
    (second b (1+u) + second b (2-u))
  have h := hasSum_le (fun k => ?_) he hh
  · have hh' := nearest hb hu
    rw [sub_eq_neg_add] at hh'
    linarith only [h,hh',outer_left hb hu,outer_right hb hu.1,
      show 0 < g b u from exp_pos _]
  rw [add_mul,show (k:ℝ)+1+u=1+u+k by ring]
  have hi : excess b (-((k:ℝ)+1+1)+u) = excess b (2-u+k) := by
    rw [show -((k:ℝ)+1+1)+u = -(2-u+k) by ring]
    simp only [excess,g,neg_sq]
  rw [hi]
  exact add_le_add (excess_outer hb (by linarith [hu.1] : 1 ≤ 1+u) k)
    (excess_outer hb (by linarith [hu.2] : 1 ≤ 2-u) k)


theorem g_sum (hb : 0 < b) (x : ℝ) : Summable (fun k : ℤ => g b (k+x)) := by
  refine (Gaussian.atom_sum 0 0 x 0 hb).congr fun k => ?_
  simp [Gaussian.atom,Gaussian.wave,g]

theorem excess_sum (hb : 0 < b) (x : ℝ) : Summable (fun k : ℤ => excess b (k+x)) := by
  refine ((Gaussian.atom_sum 0 2 x 0 hb).sub ((g_sum hb x).mul_left 0.26)).congr fun k => ?_
  simp only [Gaussian.atom,Gaussian.wave,g,excess,zero_mul,pow_zero,one_mul,mul_zero,add_zero]
  ring

theorem conditional_excess (hb : 5.5 ≤ b) (x : ℝ) : (∑' k : ℤ, excess b (k+x)) ≤ 0 := by
  have hp : 0 < b := by linarith
  let m := ⌊x+1/2⌋
  let y := x-(m:ℝ)
  have hh : (∑' k : ℤ, excess b (k+y)) = ∑' k : ℤ, excess b (k+x) := by
    rw [← (Equiv.addRight m).tsum_eq (fun k : ℤ => excess b (k+y))]
    exact tsum_congr fun k => by simp [y]
  rw [← hh]
  rcases le_total 0 y with he|he
  · exact nearest_excess hb ⟨he,by unfold y m;linarith [Int.lt_floor_add_one (x+1/2)]⟩
      (excess_sum hp _)
  rw [← (Equiv.neg ℤ).tsum_eq (fun k : ℤ => excess b (k+y))]
  have h : -y ≤ 1/2 := by unfold y m;linarith [Int.floor_le (x+1/2)]
  convert nearest_excess hb ⟨neg_nonneg.mpr he,h⟩ (excess_sum hp _) using 1
  apply tsum_congr
  intro k
  simp only [Equiv.neg_apply,Int.cast_neg,show -(k:ℝ)+y = -((k:ℝ)+ -y) by ring,
    excess,g,neg_sq]
end
end HeatKernel.FirstFoot.Ensemble
