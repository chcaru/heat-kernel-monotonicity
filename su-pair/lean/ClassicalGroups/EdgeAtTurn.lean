/-
Relations between the four jets of the determinant and the true kernel at the crossing.
-/
import ClassicalGroups.SpatialRatios

open Finset Real Filter
open scoped Topology ContDiff Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.EarlyPeak
noncomputable section

open Wronskians ShortTime EdgeJets
open Lattice (Fiber wall)

variable {m n q r : ℕ} {T t D : ℝ}

theorem K_analytic (w : Range (m+1) T) : AnalyticAt ℝ (K m T) 0 := by
  have hh := ((EarlyPeak.profile_series w).analytic (profile_continuous m w.pos).continuousAt).analyticAt
  have hd := damp_analytic m T
  have hn : damp m T 0 ≠ 0 := by simp [damp_zero]
  refine (hh.div hd hn).congr ?_
  filter_upwards [hd.continuousAt.eventually_ne hn] with x hx
  simp [EdgeJets.profile,hx]



open Transitions

theorem second_zero (h : Turn (m+1) T) : J 2 (K m T) = 0 := by
  rw [K_space m h.pos,J,second_line (space_smooth _ (flip_pos h.pos) _),
    central_form (by have := h.degree; omega : 2 ≤ m+1) 0 1 (flip_pos h.pos) (tangent m) (tangent m)]
  change deriv (F (0:Fin (m+1))) _ / _ * _ = _
  rw [(h.critical_time 0).1,zero_div,zero_mul]

theorem prof_first (h : Turn (m+1) T) :
    J 1 (EdgeJets.profile m T) = -speed m T * K m T 0 := by
  have hf := EdgeJets.first m h.pos
  have hd := (damp_terms m T).1
  unfold J at *
  rw [show EdgeJets.profile m T = K m T * damp m T from rfl,
    iteratedDeriv_mul (K_analytic h.toRange).contDiffAt (damp_analytic m T).contDiffAt]
  norm_num [sum_range_succ,Nat.choose,damp_zero,hf,hd]
  ring

theorem prof_third (h : Turn (m+1) T) :
    J 3 (EdgeJets.profile m T) = K m T 0 * J 3 (damp m T) + J 3 (K m T) := by
  have h1 := EdgeJets.first m h.pos
  have h2 := second_zero h
  unfold J at *
  rw [show EdgeJets.profile m T = K m T * damp m T from rfl,
    iteratedDeriv_mul (K_analytic h.toRange).contDiffAt (damp_analytic m T).contDiffAt]
  norm_num [sum_range_succ,Nat.choose,damp_zero,h1,h2]

theorem prof_fourth (h : Turn (m+1) T) :
    J 4 (EdgeJets.profile m T) =
      K m T 0 * J 4 (damp m T) - 4*J 3 (K m T)*speed m T + J 4 (K m T) := by
  have h1 := EdgeJets.first m h.pos
  have h2 := second_zero h
  have hd := (damp_terms m T).1
  unfold J at *
  rw [show EdgeJets.profile m T = K m T * damp m T from rfl,
    iteratedDeriv_mul (K_analytic h.toRange).contDiffAt (damp_analytic m T).contDiffAt]
  norm_num [sum_range_succ,Nat.choose,damp_zero,h1,h2,hd]
  ring

theorem exact_profile (h : Turn (m+1) T) (q : ℕ) :
    J q (EdgeJets.profile m T) * EdgeJets.weight m T / speed m T^q =
      q.factorial * (-1:ℝ)^q * adjust m q * core m T (m+q) := by
  have hp := prefactor_pos m h.pos
  have ht := h.pos
  rw [J,EarlyPeak.profile_derivative h.toRange,EdgeJets.weight,speed,amp,adjust,core,Nat.add_comm q m,
    pow_add,show -2*T = -(2*T) by ring,neg_pow (2*T),neg_pow (2*T),div_pow]
  have he : (-1:ℝ)^m * (-1)^m = 1 := by rw [← mul_pow];simp
  field_simp

  rw [sq,he,one_mul]



theorem prof_second (h : Turn (m+1) T) :
    J 2 (EdgeJets.profile m T) = K m T 0 * (speed m T^2 + d2 m T) := by
  have he : J 2 (damp m T) = speed m T^2 + d2 m T := by
    obtain ⟨hh,h0,h1,h2,_⟩ := even_data m T
    unfold J at *
    rw [damp_eq,iteratedDeriv_fun_mul (by fun_prop) hh.contDiffAt]
    simp only [exp_linear]
    norm_num [sum_range_succ,Nat.choose,h0,h1,h2]; ring
  have h1 := EdgeJets.first m h.pos
  have h2 := second_zero h
  unfold J at *
  rw [show EdgeJets.profile m T = K m T * damp m T from rfl,
    iteratedDeriv_mul (K_analytic h.toRange).contDiffAt (damp_analytic m T).contDiffAt]
  norm_num [sum_range_succ,Nat.choose,damp_zero,h1,h2,he]
end
end HeatKernel.FirstFoot.EarlyPeak
