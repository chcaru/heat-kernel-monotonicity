/-
At the true time peak, the first two spatial derivatives vanish. Collect the remaining terms through degree four.
-/
import ClassicalGroups.QuadraticJet

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.EdgeJets
noncomputable section

open Wronskians Gaussian Lattice ShortTime

variable {m n : ℕ} {T t D : ℝ}


open Transitions

theorem first (m : ℕ) (ht : 0 < T) : J 1 (K m T) = 0 := by
  rw [K_space m ht,J,iteratedDeriv_one]
  have hf := space_smooth (Nat.succ_pos m) (flip_pos ht) (Transitions.scalar 0 1)
  have he := (d_line (hf.differentiable (by norm_num)) 0 (axis m) 0).deriv
  simpa only [zero_add,zero_smul,scalar_first _ _ (flip_pos ht) (tangent m)] using he

theorem second_zero (h : Peak (m+1) T) : J 2 (K m T) = 0 := by
  rw [K_space m h.pos,J,second_line (space_smooth _ (flip_pos h.pos) _),
    central_form h.plateau.hn 0 1 (flip_pos h.pos) (tangent m) (tangent m)]
  change deriv (F (0:Fin (m+1))) _ / _ * _ = _
  rw [(h.critical 0).1,zero_div,zero_mul]

theorem speed_pos (m : ℕ) (ht : 0 < T) : 0 < speed m T := by unfold speed;positivity

theorem K_pos (m : ℕ) (ht : 0 < T) : 0 < K m T 0 := by
  rw [K_zero]; exact value_pos _ (flip_pos ht)

theorem prof_first (h : Peak (m+1) T) :
    J 1 (profile m T) = -speed m T * K m T 0 := by
  have hf := first m h.pos
  have hd := (damp_terms m T).1
  unfold J at *
  rw [show EdgeJets.profile m T = K m T * damp m T from rfl,
    iteratedDeriv_mul (K_analytic h.plateau.toWindow).contDiffAt (damp_analytic m T).contDiffAt]
  norm_num [sum_range_succ,Nat.choose,damp_zero,hf,hd]
  ring

theorem prof_third (h : Peak (m+1) T) :
    J 3 (EdgeJets.profile m T) = K m T 0 * J 3 (damp m T) + J 3 (K m T) := by
  have h1 := first m h.pos
  have h2 := second_zero h
  unfold J at *
  rw [show EdgeJets.profile m T = K m T * damp m T from rfl,
    iteratedDeriv_mul (K_analytic h.plateau.toWindow).contDiffAt (damp_analytic m T).contDiffAt]
  norm_num [sum_range_succ,Nat.choose,damp_zero,h1,h2]

theorem prof_fourth (h : Peak (m+1) T) :
    J 4 (EdgeJets.profile m T) =
      K m T 0 * J 4 (damp m T) - 4*J 3 (K m T)*speed m T + J 4 (K m T) := by
  have h1 := first m h.pos
  have h2 := second_zero h
  have hd := (damp_terms m T).1
  unfold J at *
  rw [show EdgeJets.profile m T = K m T * damp m T from rfl,
    iteratedDeriv_mul (K_analytic h.plateau.toWindow).contDiffAt (damp_analytic m T).contDiffAt]
  norm_num [sum_range_succ,Nat.choose,damp_zero,h1,h2,hd]
  ring
end
end HeatKernel.FirstFoot.EdgeJets
