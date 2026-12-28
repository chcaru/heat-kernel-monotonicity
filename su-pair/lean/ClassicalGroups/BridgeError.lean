/-
A uniform majorant on the time slab, with an extra exponential for nonzero translates.
-/
import ClassicalGroups.BridgeMajorant

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Bridge
noncomputable section

open Wronskians Radial
open Lattice (Fiber)

variable {n k : ℕ} {a c t T : ℝ} {x : Vec n}


open ShortTime (cost)

structure Panel (a c T : ℝ) : Prop where
  pos : 0 < T
  slope : 0 ≤ c
  lower : 1 ≤ span a c T

theorem fixed (hT : 0 < T) : Panel 1 0 T := ⟨hT,le_rfl,by simp [span]⟩

theorem Panel.range (p : Panel a c T) (ht : 0 < t) (hu : t ≤ T) :
    1 ≤ span a c t ∧ span a c t ≤ a := by
  have h := p.lower
  unfold span at *
  constructor <;> linarith [p.slope,mul_le_mul_of_nonneg_left hu p.slope,mul_nonneg p.slope ht.le]

theorem energy_bound (p : Panel a c T) (hn : 0 < n) (ht : 0 < t)
    (hu : t ≤ T) (h : Alcove x) (v : Fiber n 0) :
    energy a c t v.val x ≤ -(rate n t)*cost v.val - rate n T*cost v.val := by
  have hh := separation h hn v ht p.slope (p.range ht hu).1
  have hr : rate n T ≤ rate n t := one_div_le_one_div_of_le (by positivity)
    (mul_le_mul_of_nonneg_left hu (by positivity))
  have hp : 0 ≤ cost v.val := sum_nonneg fun _ _ => sq_nonneg _
  rw [show -cost v.val/((n:ℝ)^2*t) = -2 * rate n t * cost v.val by rw [rate];ring] at hh
  linarith only [hh,mul_le_mul_of_nonneg_right hr hp]

theorem norm_bound (p : Panel a c T) (hn : 0 < n) (ht : 0 < t)
    (hu : t ≤ T) (h : Alcove x) (v : Fiber n 0) :
    ‖image a c v.val t x‖ ≤ exp (-(rate n t)*cost v.val) * envelope a T v := by
  have hh := p.range ht hu
  rw [image_formula,norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  refine (mul_le_mul (exp_le_exp.mpr (energy_bound p hn ht hu h v))
    (D_bound h _ hh.1 hh.2) (norm_nonneg _) (exp_pos _).le).trans_eq ?_
  unfold envelope bound
  simp only [exp_add,prod_mul_distrib,← exp_sum,← mul_sum,cost,sub_eq_add_neg,
    neg_mul,sum_neg_distrib]
  ring

def diff (a c : ℝ) (v : Fiber n 0) : Field n :=
  fun t x => image 1 0 v.val t x - image a c v.val t x
def total (a T : ℝ) (v : Fiber n 0) := envelope 1 T v + envelope a T v

theorem total_sum (hn : 0 < n) (a : ℝ) (hT : 0 < T) :
    Summable (total (n:=n) a T) := (envelope_sum hn _ hT).add (envelope_sum hn _ hT)

theorem total_nn (a T : ℝ) (v : Fiber n 0) : 0 ≤ total a T v :=
  add_nonneg (envelope_nn _ _ _) (envelope_nn _ _ _)

theorem free_zero (a c t : ℝ) (x : Vec n) :
    image 1 0 (0 : Fin n → ℤ) t x = image a c 0 t x := by
  rw [image,image];congr 1;ext i j;simp [table,f,factor,shift]

theorem diff_bound (p : Panel a c T) (hn : 0 < n) (ht : 0 < t)
    (hu : t ≤ T) (h : Alcove x) (v : Fiber n 0) :
    ‖diff a c v t x‖ ≤ exp (-(rate n t)) * total a T v := by
  by_cases hz : v.val = 0
  · rw [diff,hz,free_zero a c,sub_self,norm_zero]
    exact mul_nonneg (exp_pos _).le (total_nn _ _ _)
  have hh : 1 ≤ cost v.val := by
    have he : 2 ≤ cost v.val := MatrixHeat.lift_cost v.property hz
    linarith
  refine (norm_sub_le _ _).trans ((add_le_add (norm_bound (fixed p.pos) hn ht hu h v)
    (norm_bound p hn ht hu h v)).trans ?_)
  rw [← mul_add,← total]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr
    (by nlinarith [rate_pos hn ht])) (total_nn _ _ _)
end
end HeatKernel.FirstFoot.Bridge
