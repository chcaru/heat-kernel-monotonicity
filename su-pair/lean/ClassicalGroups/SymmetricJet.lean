/-
At a symmetric point the first variation vanishes and the Hessian is scalar on the trace-zero hyperplane.
-/
import ClassicalGroups.Exchangeable

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Transitions
noncomputable section

open Turns Wronskians Weyl

variable {n : ℕ} {u : Vec n} {t : ℝ}

variable {f : Vec n → ℝ}

theorem Sym.first_zero (hs : Sym f) (hf : ContDiff ℝ 2 f) (a : Fin n)
    (x : Vec n) (hx : ∑ i, x i = 0) : fderiv ℝ f 0 x = 0 := by
  have he (i) : fderiv ℝ f 0 (ei i) = fderiv ℝ f 0 (ei a) := by
    simpa only [perm_unit,Equiv.symm_swap,Equiv.swap_apply_left] using!
      hs.first hf (Equiv.swap a i) 0 (ei a)
  rw [← sum_vector x,map_sum]
  simp only [map_smul,he,← sum_smul,hx,zero_smul]

theorem Sym.entries (hs : Sym f) (hf : ContDiff ℝ 2 f) {a b : Fin n} (hab : a ≠ b)
    (i j : Fin n) : Transitions.second f 0 (ei i) (ei j) =
    Transitions.second f 0 (ei a) (ei b) +
      if i = j then Transitions.second f 0 (ei a) (ei a) - Transitions.second f 0 (ei a) (ei b) else 0 := by
  by_cases h : i = j
  · subst j
    rw [if_pos rfl,add_sub_cancel]
    simpa only [perm_unit,Equiv.symm_swap,Equiv.swap_apply_left] using
      hs.second hf (Equiv.swap a i) (ei a) (ei a)
  obtain ⟨p,ha,hb⟩ := transport hab h
  simpa only [if_neg h,add_zero,perm_unit,ha,hb] using hs.second hf p (ei a) (ei b)

theorem Sym.scalar (hs : Sym f) (hf : ContDiff ℝ 2 f) (hn : 2 ≤ n) :
    ∃ c : ℝ, ∀ x : Vec n, ∑ i, x i = 0 → Transitions.second f 0 x x = c * ∑ i, (x i)^2 := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  have hn' : a ≠ b := by simp [a,b]
  let c := Transitions.second f 0 (ei a) (ei a) - Transitions.second f 0 (ei a) (ei b)
  refine ⟨c,fun x hx => ?_⟩
  have he (i) : Transitions.second f 0 (ei i) x = x i * c := by
    conv_lhs => rw [← sum_vector x,map_sum]
    simp only [map_smul,smul_eq_mul,hs.entries hf hn' i,mul_add,mul_ite,mul_zero,
      sum_add_distrib,← sum_mul,hx,zero_mul,zero_add,sum_ite_eq,mem_univ,if_true]
    rfl
  conv_lhs => arg 1; rhs; rw [← sum_vector x]
  rw [map_sum,_root_.sum_apply,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul,_root_.smul_apply,smul_eq_mul,he]
  ring
end
end HeatKernel.FirstFoot.Transitions
