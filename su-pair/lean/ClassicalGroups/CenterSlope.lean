/-
The scalar collision value and its time derivative at the crossing.
-/
import ClassicalGroups.OneBlock

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


def velocity (b : Fin n) (t : ℝ) := deriv (ShortTime.F b) t * ((2*π)^2/((n:ℝ)^2-1))

theorem length_axis (i : Fin n) : ∑ k, (center (ei i) k)^2 = q n 1 := by
  have hn : (0:ℝ) < n := by exact_mod_cast Fin.pos i
  have he (k : Fin n) : (center (ei i) k)^2 =
      (if k = i then (1:ℝ)-2/n else 0) + (1/(n:ℝ))^2 := by
    by_cases h : k = i <;> simp [center,ei,Pi.single_apply,h]
    ring
  rw [sum_congr rfl (fun k _ => he k)]
  simp [sum_add_distrib,q]
  field_simp
  ring

theorem A_center (hn : 2 ≤ n) (b : Fin n) (t s : ℝ) (h : i ≠ j) :
    (heat b t).A i j (origin n s) = velocity b (time t s) := by
  have he := (heat b t).one_second h s
  rw [diagonal_heat,origin,atPoint_zero] at he
  have ht : Geometric.Tangent (generator (center (ei i))) :=
    ⟨skew _,traceless.mpr (center_sum (Fin.pos b) _)⟩
  rw [scalar_hessian hn b 1 (time_pos t s) ht] at he
  have hh : Geometric.pairing (generator (center (ei i))) (generator (center (ei i))) =
      (2*π)^2*q n 1 := (square_cost (center (ei i))).trans (by rw [length_axis])
  rw [hh] at he
  apply mul_left_cancel₀ (one_pos h).ne'
  rw [origin,← he,velocity]
  unfold ShortTime.F
  ring

def Acceleration (b : Fin n) (t : ℝ) : Prop :=
  deriv (ShortTime.F b) t = 0 ∧ deriv (deriv (ShortTime.F b)) t < 0

theorem crossing (hn : 2 ≤ n) (b : Fin n) (ht : 0 < t) (h : Acceleration b t) (hij : i ≠ j) :
    (heat b t).A i j 0 = 0 ∧ D (clock n) ((heat b t).A i j) 0 < 0 := by
  have he : (fun r : ℝ => (0:E n)+r • clock n) = origin n := by
    ext r <;> simp [clock,origin]
  have hd := D_line ((heat b t).A_smooth i j) 0 (clock n)
  simp_rw [congrFun he,A_center hn b t _ hij,velocity] at hd
  have hf : DifferentiableAt ℝ (deriv (ShortTime.F b)) t := by
    by_contra hh
    exact h.2.ne (deriv_zero_of_not_differentiableAt hh)
  have hv := hf.hasDerivAt
  have hs := dtime t 0
  rw [time_zero ht] at hs
  have hw : HasDerivAt (deriv (ShortTime.F b)) (deriv (deriv (ShortTime.F b)) t) (time t 0) := by
    rw [time_zero ht];exact hv
  rw [hd.unique ((hw.comp 0 hs).mul_const ((2*π)^2/((n:ℝ)^2-1)))]
  constructor
  · rw [← origin_zero n,A_center hn b t 0 hij,time_zero ht,velocity,h.1,zero_mul]
  have hh : (2:ℝ) ≤ n := by exact_mod_cast hn
  exact mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos h.2 ht) (div_pos
    (by positivity) (by nlinarith))
end
end HeatKernel.FirstFoot.Branches
