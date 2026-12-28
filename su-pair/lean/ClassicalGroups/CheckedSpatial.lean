/-
Recover the cubic and quartic derivatives at the critical time.
-/
import ClassicalGroups.NormalizedTime

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck.Bounds
noncomputable section

open ShortTime

variable {m n i j k r : ℕ} {T x y z : ℝ} {a b c : Box}

open Wronskians EdgeJets
open scoped Matrix.Norms.L2Operator

theorem K_analytic (w : EdgeRange m T) : AnalyticAt ℝ (K m T) 0 := by
  have hh := ((CentralCheck.profile_series w).analytic (profile_continuous m w.pos).continuousAt).analyticAt
  have hd := damp_analytic m T
  have hn : damp m T 0 ≠ 0 := by simp [damp_zero]
  refine (hh.div hd hn).congr ?_
  filter_upwards [hd.continuousAt.eventually_ne hn] with x hx
  simp [EdgeJets.profile,hx]



open Transitions

theorem second_zero (h : Root m T) : J 2 (K m T) = 0 := by
  rw [K_space m h.pos,J,second_line (space_smooth _ (flip_pos h.pos) _),
    central_form (by have := h.degree; omega : 2 ≤ m+1) 0 1 (flip_pos h.pos) (tangent m) (tangent m)]
  change deriv (F (0:Fin (m+1))) _ / _ * _ = _
  rw [h.critical.1,zero_div,zero_mul]

theorem prof_third (h : Root m T) :
    J 3 (EdgeJets.profile m T) = K m T 0 * J 3 (damp m T) + J 3 (K m T) := by
  have h1 := EdgeJets.first m h.pos
  have h2 := second_zero h
  unfold J at *
  rw [show EdgeJets.profile m T = K m T * damp m T from rfl,
    iteratedDeriv_mul (K_analytic h.window).contDiffAt (damp_analytic m T).contDiffAt]
  norm_num [sum_range_succ,Nat.choose,damp_zero,h1,h2]

theorem prof_fourth (h : Root m T) :
    J 4 (EdgeJets.profile m T) =
      K m T 0 * J 4 (damp m T) - 4*J 3 (K m T)*speed m T + J 4 (K m T) := by
  have h1 := EdgeJets.first m h.pos
  have h2 := second_zero h
  have hd := (damp_terms m T).1
  unfold J at *
  rw [show EdgeJets.profile m T = K m T * damp m T from rfl,
    iteratedDeriv_mul (K_analytic h.window).contDiffAt (damp_analytic m T).contDiffAt]
  norm_num [sum_range_succ,Nat.choose,damp_zero,h1,h2,hd]
  ring

theorem cubic_quartic (h : Root m T) : J 3 (K m T) < 0 ∧ 0 < J 4 (K m T) := by
  have h0 : K m T 0 = prefactor m T * actual m 0 T := (K_zero m T).trans (at_center h.window)
  have h3 := prof_third h
  rw [(damp_terms m T).2.1,h0] at h3
  have h4 := prof_fourth h
  rw [(damp_terms m T).2.2,h0] at h4
  have hp (q : ℕ) : J q (EdgeJets.profile m T) =
      q.factorial * (prefactor m T * actual m q T) := CentralCheck.profile_derivative h.window q
  rw [hp] at h3 h4
  norm_num [Nat.factorial] at h3 h4
  have he : J 3 (K m T) = prefactor m T * cubic m T := by
    rw [cubic]
    linarith only [h3]
  have hf : J 4 (K m T) = prefactor m T * fourth m T := by
    rw [fourth]
    rw [he] at h4
    linarith only [h4]
  rw [he,hf]
  exact ⟨mul_neg_of_pos_of_neg (prefactor_pos m h.pos) h.cubic,
    mul_pos (prefactor_pos m h.pos) h.quartic⟩
end
end HeatKernel.FirstFoot.CentralCheck.Bounds
