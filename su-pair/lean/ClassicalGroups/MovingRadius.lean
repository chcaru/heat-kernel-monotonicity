/-
An elementary logarithmic estimate for the Cauchy radius.
-/
import ClassicalGroups.ProfileWindow

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Layer
noncomputable section

open Wronskians ShortTime EdgeJets
open EarlyPeak (P symmetric constant recurrence)

variable {m n a b j q r : ℕ} {T z x y D : ℝ}

theorem radius_pos (hl : 0 ≤ x) (hu : x ≤ 1/4) : 0 < radius x :=
  div_pos (by linarith) (by linarith)

theorem radius_lt (hl : 0 < x) : radius x < 1 := by
  rw [radius,div_lt_one (by linarith)]
  linarith

theorem radius_slope (hl : 0 ≤ x) (hu : x ≤ 1/4) :
    -(2*x+3/4*x^3) ≤ log (radius x) := by
  let f (u : ℝ) := 2*u+3/4*u^3+log (1-u)-log (1+u)
  have hd (u : ℝ) (h : u ∈ Set.Icc (0:ℝ) (1/4)) :
      HasDerivAt f (u^2*(1-9*u^2)/(4*(1-u^2))) u := by
    have h1 : 0 < 1-u := by linarith [h.2]
    have h2 : 0 < 1+u := by linarith [h.1]
    have h3 : 0 < 1-u^2 := by nlinarith [h.1,h.2]
    refine (((((hasDerivAt_id' u).const_mul 2).add
      (((hasDerivAt_id' u).pow 3).const_mul (3/4))).add
      (((hasDerivAt_id' u).const_sub 1).log h1.ne')).sub
      (((hasDerivAt_id' u).const_add 1).log h2.ne')).congr_deriv ?_
    norm_num
    field_simp
    ring
  have hm : MonotoneOn f (Set.Icc 0 (1/4)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (fun u h =>
      (hd u h).continuousAt.continuousWithinAt) (fun u h =>
      (hd u (interior_subset h)).differentiableAt.differentiableWithinAt) ?_
    intro u h
    have hh := interior_subset h
    rw [(hd _ hh).deriv]
    have ha : 0 ≤ 1-9*u^2 := by nlinarith [hh.1,hh.2]
    have hb : 0 ≤ 1-u^2 := by nlinarith
    positivity
  have he := hm (Set.left_mem_Icc.mpr (by norm_num)) ⟨hl,hu⟩ hl
  simp [f] at he
  rw [radius,log_div (by linarith) (by linarith)]
  linarith

theorem radius_simple (hl : 0 < x) (hu : x ≤ 1/4) :
    radius x / (1+radius x) = (1-x)/2 ∧ x ≤ 1-radius x := by
  have hh := radius_pos hl.le hu
  constructor
  · rw [div_eq_iff (by linarith)]
    unfold radius
    field_simp
    ring
  rw [radius]
  field_simp
  nlinarith
end
end HeatKernel.FirstFoot.Layer
