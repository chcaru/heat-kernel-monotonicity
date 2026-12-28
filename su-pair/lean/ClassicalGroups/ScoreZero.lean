/-
A single, simple zero of the time derivative in the short-time interval.
-/
import ClassicalGroups.RankMargin

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.ShortTime
noncomputable section

open Wronskians Gaussian Lattice

variable {n : ℕ} {T t : ℝ} {z : ℂ}


namespace Large

variable (h : Large n)
include h

theorem falling (hs : start n ≤ T) :
    ∃ v, HasDerivAt (score n) v T ∧ v < 0 := by
  have p := h.plateau.mono hs
  have ht := p.pos
  obtain ⟨c,hc,he⟩ := correction_slope p
  have hd := ((((hasDerivAt_const T (order n)).sub
    ((hasDerivAt_const T (rho n)).div (hasDerivAt_id' T) ht.ne')).sub
    ((hasDerivAt_id' T).const_mul (ShortTime.decay n))).add hc)
  refine ⟨rho n/T^2 - ShortTime.decay n + c,hd.congr_deriv (by ring),?_⟩
  apply neg_of_mul_neg_right _ ht.le
  rw [mul_add,mul_sub,show T*(rho n/T^2) = rho n/T by field_simp]
  unfold start at hs
  linarith [rho_control p,mul_le_mul_of_nonneg_left h.decay ht.le,h.errors,h.sq,h.big]

theorem continuous_score : ContinuousOn (score n) (Set.Ici (start n)) :=
  fun _ ht => (h.falling ht).choose_spec.1.continuousAt.continuousWithinAt

theorem score_anti : StrictAntiOn (score n) (Set.Ici (start n)) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici _) h.continuous_score ?_
  intro x hx
  obtain ⟨v,hv,hn⟩ := h.falling (interior_subset hx)
  rw [hv.deriv];exact hn

theorem low_pos : 0 < score n ((n:ℝ)^2/3) := by
  have p := h.plateau.mono (show start n ≤ (n:ℝ)^2/3 by unfold start; nlinarith)
  have he := mul_le_mul_of_nonneg_right (decay_bound p.hn).2 p.pos.le
  have hc := (abs_le.mp (correction_bound p)).1
  unfold score order dimHalf
  linarith [rho_control p,h.sq,h.big,h.errors]

theorem high_neg : score n ((n:ℝ)^2) < 0 := by
  have p := h.plateau.mono (show start n ≤ (n:ℝ)^2 by unfold start; nlinarith)
  have he := mul_le_mul_of_nonneg_right h.decay p.pos.le
  have hc := (abs_le.mp (correction_bound p)).2
  unfold score order dimHalf
  linarith [div_nonneg (rho_nonneg p.npos) p.pos.le,h.sq,h.big,h.errors]

theorem zero : ∃ T, (n:ℝ)^2/3 < T ∧ T < (n:ℝ)^2 ∧ score n T = 0 := by
  have h0 : start n ≤ (n:ℝ)^2/3 := by unfold start;nlinarith
  obtain ⟨T,⟨h1,h2⟩,h3⟩ := intermediate_value_Icc'
    (show (n:ℝ)^2/3 ≤ (n:ℝ)^2 by nlinarith)
    (h.continuous_score.mono (fun _ hx => h0.trans hx.1)) (show (0:ℝ) ∈
      Set.Icc (score n ((n:ℝ)^2)) (score n ((n:ℝ)^2/3)) from ⟨h.high_neg.le,h.low_pos.le⟩)
  exact ⟨T,h1.lt_of_ne (fun e => by rw [← e] at h3; exact h.low_pos.ne' h3),
    h2.lt_of_ne (fun e => by rw [e] at h3;exact h.high_neg.ne h3),h3⟩

end Large
end
end HeatKernel.FirstFoot.ShortTime
