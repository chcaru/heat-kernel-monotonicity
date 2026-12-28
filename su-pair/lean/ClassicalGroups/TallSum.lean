/-
Combining the geometric series, Cauchy identities and the permutation count.
-/
import ClassicalGroups.HeatBudget

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


abbrev Record (n : ℕ) := Equiv.Perm (Fin n) × (Diagram n × Diagram n) × Counts n

def reserve (u : ℝ) (v : Record n) :=
  (1/(n.factorial:ℝ)) *
    ((activity (fuel u) v.2.1.1 * activity (fuel u) v.2.1.2)*tails v.2.2)

theorem tails_nn (g : Counts n) : 0 ≤ tails g := by unfold tails; positivity
theorem reserve_nn (u : ℝ) (v : Record n) : 0 ≤ reserve u v :=
  mul_nonneg (by positivity) (mul_nonneg
    (mul_nonneg (active (exp_pos _).le _) (active (exp_pos _).le _)) (tails_nn _))

theorem tails_sum (n : ℕ) :
    HasSum (tails (n := n)) ((1-exp (-16))⁻¹ ^ n) := by
  induction n with
  | zero => unfold tails;simp
  | succ n ih =>
    have he := hasSum_geometric_of_lt_one (exp_pos (-16)).le
      (exp_lt_one_iff.mpr (by norm_num))
    rw [← (Fin.consEquiv (n := n) (fun _ => ℕ)).hasSum_iff,pow_succ']
    refine (he.mul ih (he.summable.mul_of_nonneg ih.summable
      (fun _ => by dsimp;positivity) tails_nn)).congr_fun fun p => ?_
    simp [Fin.prod_univ_succ,Fin.consEquiv,tails]

theorem reserve_sum (hn : 0 < n) {u : ℝ} (hu : 128 ≤ u) :
    HasSum (reserve (n := n) u)
      (((1-fuel u)⁻¹ ^ (n^2))^2 * ((1-exp (-16))⁻¹ ^ n)) := by
  have hf := cauchy hn (show 0 ≤ fuel u from (exp_pos _).le)
    (exp_lt_one_iff.mpr (by linarith : -(u-1) < 0))
  rw [one_div,← inv_pow] at hf
  have hp := hf.mul hf (hf.summable.mul_of_nonneg hf.summable
    (active (exp_pos _).le) (active (exp_pos _).le))
  have ht := tails_sum n
  have hm := hp.mul ht (hp.summable.mul_of_nonneg ht.summable
    (fun _ => mul_nonneg (active (exp_pos _).le _) (active (exp_pos _).le _)) tails_nn)
  have hl : HasSum (fun _ : Equiv.Perm (Fin n) => 1/(n.factorial:ℝ)) 1 := by
    convert hasSum_fintype (fun _ : Equiv.Perm (Fin n) => 1/(n.factorial:ℝ)) using 1
    rw [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
      nsmul_eq_mul]
    field_simp
  have hh := hl.mul hm (hl.summable.mul_of_nonneg hm.summable
    (fun _ => by dsimp;positivity) (fun _ => mul_nonneg
      (mul_nonneg (active (exp_pos _).le _) (active (exp_pos _).le _)) (tails_nn _)))
  rw [one_mul] at hh
  rw [sq];exact hh
end
end HeatKernel.FirstFoot.LateTime
