/-
The time derivative as the full trace in centered normal coordinates.
-/
import ClassicalGroups.WallTrace

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions
open Geometric MatrixHeat

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


def Admissible (z : E n) := ∀ i j, gap i j z = 0 ∨ ¬ Lattice.wall (gap i j z)

def pair (F : Family n) (z : E n) (i j : Fin n) :=
  if i = j then 0 else curvature (gap i j z) * F.A i j z

theorem pair_exchange (F : Family n) (z : E n) (i j : Fin n) :
    pair F z i j = pair F z j i := by
  by_cases h : i = j
  · rw [h]
  rw [pair,pair,if_neg h,if_neg (Ne.symm h),show gap i j z = -gap j i z by simp [gap],
    curv_neg,F.A_swap h]

theorem Q_mul (b : Fin n) (t : ℝ) (z : E n) (X : Mat n) (r : ℝ) :
    Q b t z (r • X) = r^2 * Q b t z X := by
  simp [Q,map_smul,smul_eq_mul,sq,mul_assoc]

theorem diag_Q (b : Fin n) (t : ℝ) (z : E n) (i : Fin n) :
    (2*π)^2 * Q b t z (canonical n (.inl i)) = D (column i) ((heat b t).G i) z := by
  rw [canonical,balanced_eq,generator_smul,Q_mul,diagonal_heat]
  unfold Q
  field_simp

theorem off_Q (hn : 3 ≤ n) (b : Fin n) (t : ℝ) (hz : Admissible z)
    (i j : Fin n) (a : Bool) :
    (2*π)^2 * Q b t z (canonical n (.inr ((i,j),a))) =
      if i < j then pair (heat b t) z i j else 0 := by
  rw [canonical,normalizedPair]
  split
  next h =>
    let c := if a then (1:ℂ) else Complex.I
    have hc : c * conj c = 1 := by unfold c;split <;> simp
    rw [Q_mul,mul_left_comm,pair,if_neg h.ne]
    rw [inv_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    rcases hz i j with he|he
    · rw [rot_collision hn b t h.ne z he hc,he,curv_zero];ring
    rw [rot_formula hn b t h.ne z he hc]; ring
  simp [Q]

theorem time_diff (b : Fin n) (t : ℝ) (z : E n) :
    D (clock n) (heat b t).val z = time t z.1 * ∑ a, Q b t z (canonical n a) := by
  have hd := D_line (heat b t).smooth z (clock n)
  have he : (fun r : ℝ => (heat b t).val (z+r • clock n)) =
      fun r => Weyl.density (time t (z.1+r)) (atPoint b z.2) := by
    ext r; simp [heat_val,clock]
  rw [he] at hd
  have hf := canonical_frame b
  have hh := (MatrixHeat.equation (Fin.pos b) hf).heat _ (time_pos t z.1) (atPoint b z.2)
  have ht : HasDerivAt (fun r => time t (z.1+r)) (time t z.1) 0 := by
    simpa [Function.comp_def] using (dtime t (z.1+0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add z.1)
  have hi : HasDerivAt (fun r => Weyl.density r (atPoint b z.2))
      (rate hf (Weyl.density (time t z.1)) (atPoint b z.2)) (time t (z.1+0)) := by
    rw [add_zero];exact hh
  have hu := hi.comp (h := fun r => time t (z.1+r)) 0 ht
  rw [hd.unique hu,← hh.deriv,time_trace _ (time_pos _ _) _ hf,mul_comm]
  rfl
end
end HeatKernel.FirstFoot.Branches
