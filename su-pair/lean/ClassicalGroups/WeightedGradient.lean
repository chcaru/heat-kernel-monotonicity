/-
Two differential operators. The first removes the positive time factor and the second tests strict decrease of the scaled first derivative.
-/
import ClassicalGroups.AppliedSeries

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

def drift (n u x : ℝ) := (n^2-1)/2*x - n*(n^2-1)*u/12 - (1-1/n)*x^2
def score (n u : ℝ) (f : ℝ → ℝ) (x : ℝ) := drift n u x * f x + x^2*deriv f x
def shape (n : ℝ) (g : ℝ → ℝ) (x : ℝ) := n*g x - (x-n)*deriv g x
def check (n u : ℝ) (f : ℝ → ℝ) := shape n (score n u f)

theorem score_scale (n u c : ℝ) (f : ℝ → ℝ) :
    score n u (fun x => c*f x) = fun x => c*score n u f x := by
  ext x
  rw [score,score,deriv_const_mul_field]
  ring

theorem shape_scale (n c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    shape n (fun x => c*f x) x = c*shape n f x := by
  rw [shape,shape,deriv_const_mul_field]
  ring

theorem score_rows {N : ℤ} (hN : 0 < N) (L : ℤ) (cs : Rows) :
    series (operate (growth N L) 0 cs) =
      fun x => pref N * score N ((L:ℝ)/digits) (series cs) x := by
  have hp : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hd : (digits:ℝ) ≠ 0 := by unfold digits;positivity
  ext x
  rw [score,mul_add,← mul_assoc,← mul_assoc]
  refine apply_rows _ _ _ _ ?_ _
  intro a p
  simp only [growth,at_plus,at_times,atReal,pref,drift]
  push_cast
  field_simp
  ring

theorem shape_rows (N : ℤ) (cs : Rows) (x : ℝ) :
    series (operate (pressure N) 0 cs) x = shape N (series cs) x := by
  rw [shape,sub_eq_add_neg,← neg_mul]
  refine apply_rows _ _ _ _ ?_ _
  intro a p
  simp only [pressure,at_plus,at_times,atReal]
  push_cast
  ring

theorem check_rows (m : ℕ) (L : ℤ) (cs : Rows) (x : ℝ)
    (hw : 0 < weight m 0) :
    series (signRows m (weight m 0) L cs) x =
      weight m 0 * (pref (m+1):ℝ) *
        (check (m+1) ((L:ℝ)/digits) (estimate m 0 cs) x - 1/2) := by
  have hp : (weight m 0:ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  have he : estimate m 0 cs = fun x => ((-1:ℝ)^m / weight m 0) * series cs x := by
    ext t
    rw [estimate,series]
    ring
  simp only [signRows,apply_deduct,apply_scale,shape_rows,score_rows (by positivity :
    (0:ℤ) < m+1),shape_scale,check,he,score_scale]
  unfold pref
  push_cast
  field_simp
  ring
end
end HeatKernel.FirstFoot.CentralCheck
