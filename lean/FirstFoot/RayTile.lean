/-
The integral of the count over a period from its finitely many signed lengths.
-/
import FirstFoot.RayRise

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace RayCount

open MeasureTheory Contour Circle
open scoped Interval

variable {n : ℕ} {T : ℝ} {X : ℤ → ℝ}

def tile (X : ℤ → ℝ) (x : ℝ) (i : ℤ) := signedInterval (X i-x) (x-X (0-i))

theorem tile_sum (h : Tails X) (x t : ℝ) :
    HasSum (fun i => tile X x i t) (count X 0 x t) := by
  suffices Summable (fun i => tile X x i t) from this.hasSum
  have hu := ((h (x+t)).add ((Equiv.neg ℤ).summable_iff.mpr (h (x-t)))).add
    (hasSum_ite_eq (0:ℤ) (1:ℝ)).summable
  refine Summable.of_norm_bounded hu ?_
  intro i
  simp only [tile,signedInterval,Real.norm_eq_abs,Function.comp_apply,
    Equiv.neg_apply,zero_sub]
  have ha := odds_pos X (x+t) i
  have hb := odds_pos X (x-t) (-i)
  split
  next he =>
    rw [abs_one]
    rcases lt_trichotomy 0 i with hi|hi|hi
    · rw [odds,if_neg hi.not_ge,if_neg hi.ne',add_zero]
      linarith only [hb,one_lt_exp_iff.mpr (show 0 < x+t-X i by linarith [he.1])]
    · rw [if_pos hi.symm]
      linarith only [ha,hb]
    rw [show odds X (x-t) (-i) = exp (x-t-X (-i)) from if_neg (by omega),
      if_neg hi.ne,add_zero]
    linarith only [ha,one_lt_exp_iff.mpr (show 0 < x-t-X (-i) by linarith [he.2])]
  split
  next he =>
    rw [abs_neg,abs_one]
    rcases lt_or_ge 0 i with hi|hi
    · rw [show odds X (x-t) (-i) = exp (X (-i)-(x-t)) from if_pos (by omega),
        if_neg hi.ne',add_zero]
      linarith only [ha,one_lt_exp_iff.mpr (show 0 < X (-i)-(x-t) by linarith [he.1])]
    rw [odds,if_pos hi]
    have hh := one_lt_exp_iff.mpr (show 0 < X i-(x+t) by linarith [he.2])
    split <;> linarith only [hh,hb]
  rw [abs_zero]
  split <;> linarith only [ha,hb]

theorem tile_wrap (hr : OrderedLift n T X) (ht : 0 < T) (x : ℝ) :
    count X 0 x = fun t => ∑ i ∈ range n, wrapped T (tile X x i) t := by
  funext t
  have hs := residue_sum (tile_sum (fun c => hr.summable_odds ht c) x t) (hr.degree_pos ht) 0
  rw [zero_add,← range_eq_Ico] at hs
  rw [← hs]
  refine sum_congr rfl fun i _ => ?_
  unfold wrapped
  rw [← (Equiv.neg ℤ).tsum_eq (fun j : ℤ => tile X x i (t+j*(2*T)))]
  refine tsum_congr fun j => ?_
  have hh : 0-((i:ℤ)+j*n) = 0-i+(-j)*n := by ring
  simp only [tile,hr.shift_int,hh,Equiv.neg_apply,Int.cast_neg]
  unfold signedInterval
  split_ifs <;> first | rfl | grind

theorem tile_int (ht : 0 < T) (X : ℤ → ℝ) (x : ℝ) (i : ℤ) :
    IntegrableOn (wrapped T (tile X x i)) (Set.Ioc (-T) T) ∧
    (∫ t in Set.Ioc (-T) T, wrapped T (tile X x i) t) = x-X (0-i)-(X i-x) := by
  have he := signed_eval (a := X i-x) (b := x-X (0-i))
    (continuous_const (y := (1:ℝ)) |>.intervalIntegrable _ _)
  simp only [one_mul,intervalIntegral.integral_const,smul_eq_mul,mul_one] at he
  exact ⟨(fold_line ht he.1).1,(fold_line ht he.1).2.trans he.2⟩

theorem period_int (hr : OrderedLift n T X) (ht : 0 < T) (x : ℝ) :
    IntegrableOn (count X 0 x) (Set.Ioc (-T) T) ∧
    (∫ t in Set.Ioc (-T) T, count X 0 x t) =
      ∑ i ∈ range n, (x-X (0-i)-(X i-x)) := by
  rw [tile_wrap hr ht x]
  have hi (i : ℕ) (_ : i ∈ range n) := (tile_int ht X x i).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  exact sum_congr rfl fun i _ => (tile_int ht X x i).2

end RayCount

end
end HeatKernel.FirstFoot
