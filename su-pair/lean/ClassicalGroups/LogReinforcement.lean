/-
Comparison of the local quartic term with the loss of the entire half-shift product.
-/
import ClassicalGroups.ClassSignal

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


theorem log_four {w : ℝ} (hw : w ∈ Set.Ioo (0:ℝ) 1) :
    log (1-w) ≤ -(0.77*w+1.17*w^2) := by
  let f := fun x => log (1-x)+x+x^2/2+x^3/3+x^4/4
  have hd (x : ℝ) (hx : x < 1) : HasDerivAt f (-(x^4)/(1-x)) x := by
    have h := hasDerivAt_id' x
    have hp : 0 < 1-x := by linarith
    have he := (((((h.const_sub 1).log hp.ne').fun_add h).fun_add
      ((h.pow 2).div_const 2)).fun_add ((h.pow 3).div_const 3)).fun_add ((h.pow 4).div_const 4)
    exact he.congr_deriv (by norm_num;field_simp;ring)
  have hc : AntitoneOn f (Set.Iio 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => -(x^4)/(1-x))
      (convex_Iio _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt) ?_ ?_
    · exact fun x hx => (hd x (Set.mem_Iio.mp (interior_subset hx))).hasDerivWithinAt
    intro x hx
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sub_nonneg.mpr
      (show x < 1 from Set.mem_Iio.mp (interior_subset hx)).le)
  have hh := hc (show (0:ℝ) ∈ Set.Iio 1 by simp) hw.2 hw.1.le
  simp only [f,sub_zero,log_one,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),
    zero_pow (by decide : 4 ≠ 0),zero_div,add_zero] at hh
  have h1 : 0 ≤ w*(w-0.6)^2*(w/4+19/30) := by have := hw.1;positivity
  linarith only [hh,h1,hw.1]

theorem log_small {w : ℝ} (hx : w ∈ Set.Icc (0:ℝ) 0.01) :
    -w - 0.52*w^2 ≤ log (1-w) := by
  let f := fun x => log (1-x) + x + 0.52*x^2
  have hd (x : ℝ) (h : x ∈ Set.Icc (0:ℝ) 0.01) :
      HasDerivAt f (x*(0.04-1.04*x)/(1-x)) x := by
    have ha := hasDerivAt_id' x
    have hp : 0 < 1-x := by linarith [h.2]
    exact ((((ha.const_sub 1).log hp.ne').fun_add ha).fun_add
      ((ha.pow 2).const_mul 0.52)).congr_deriv (by norm_num;field_simp;ring)
  have hc : MonotoneOn f (Set.Icc 0 0.01) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun x => x*(0.04-1.04*x)/(1-x))
      (convex_Icc _ _) (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).hasDerivWithinAt) ?_
    intro x hx
    obtain ⟨h0,h1⟩ := interior_subset hx
    exact div_nonneg (mul_nonneg h0 (by linarith)) (by linarith)
  have hh := hc (show (0:ℝ) ∈ Set.Icc 0 0.01 by norm_num) hx hx.1
  norm_num [f] at hh
  linarith only [hh]


theorem one_bound {w u : ℝ} (hw : w ∈ Set.Ioo (0:ℝ) 1)
    (hu : u ∈ Set.Icc (0:ℝ) 0.01) :
    -w*u + (log (1-w)+0.77*w)*(0.45*u^2) ≤ log (1-w*u) := by
  have he := log_small (w := w*u) ⟨mul_nonneg hw.1.le hu.1,
    (mul_le_of_le_one_left hu.1 hw.2.le).trans hu.2⟩
  linarith only [he,mul_le_mul_of_nonneg_right (log_four hw) (sq_nonneg u),
    sq_nonneg (w*u)]
end
end HeatKernel.FirstFoot.Ensemble
