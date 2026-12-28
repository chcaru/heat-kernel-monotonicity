/-
Matching the Hessian coefficients with partial derivatives on the closed cube.
-/
import ClassicalGroups.Coefficients

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

variable {P : M.El} {m : ℕ} {F : Coord m → ℝ} {f : Coord M.r → ℝ}

theorem coef_id (hf : Differentiable ℝ F)
    (e : ∀ x : Coord M.r, F (sums m x) = f x) (P : M.El) (i : Fin M.r) :
    coef (M.adjusted m F) (listS m P) (M.x P i) = dir f i (M.x P) / 2 := by
  let v := M.x P
  let u := fun s (j : Fin m) => pS (Function.update v i s) (j.val+1) + M.G.extra/2
  let w := fun s (j : Fin m) => (j.val+1:ℝ) * s ^ j.val
  have hu (j : Fin m) : HasDerivAt (fun s => u s j) (w (v i) j) (v i) := by
    have hh : (fun s => u s j) = fun s => ((∑ a ∈ univ.erase i, v a ^ (j.val+1)) +
        s ^ (j.val+1)) + M.G.extra/2 := by
      funext s
      unfold u pS
      rw [← sum_erase_add _ _ (mem_univ i),Function.update_self]
      congr 2
      exact sum_congr rfl fun a ha => by rw [Function.update_of_ne (mem_erase.mp ha).1]
    rw [hh]
    simpa [w] using (((hasDerivAt_pow (j.val+1) (v i)).const_add
      (∑ a ∈ univ.erase i, v a ^ (j.val+1))).add_const ((M.G.extra:ℝ)/2))
  have hv : u (v i) = listS m P := by
    have h := M.moment_angles 1 P
    rw [inv_one,one_mul] at h
    funext j
    simp only [u,Function.update_eq_self,listS,h,liftS,x,v]
  have hs : (fun s => M.adjusted m F (u s)) = slice f v i := by
    funext s
    simp only [adjusted,u,add_sub_cancel_right]
    exact e _
  have ha : Differentiable ℝ (M.adjusted m F) := hf.comp (by fun_prop :
    Differentiable ℝ (fun x : Coord m => fun i => x i - M.G.extra / 2))
  have hh := chain_first ha u w (v i) hu
  rw [hv,hs] at hh
  exact congrArg (· / 2) hh.deriv.symm

theorem on_group (e : ∀ x : Coord M.r, F (sums m x) = f x) :
    M.adjusted m F ∘ listS m = M.value f := M.profile_value e

theorem plus_slope (hp : P * P = 1) (hm : M.multi P ≠ 0) : ∃ i, M.x P i = 1 := by
  by_contra! h
  have he := M.count_pos hp
  simp only [fun i => (M.binary hp i).resolve_right (h i),sum_const_zero] at he
  exact hm (by exact_mod_cast he.symm)

theorem minus_slope (hp : P * P = 1) (hm : M.multi P ≠ M.r) : ∃ i, M.x P i = 0 := by
  by_contra! h
  have he := M.count_pos hp
  simp only [fun i => (M.binary hp i).resolve_left (h i),sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one] at he
  exact hm (by exact_mod_cast he.symm)
end Model

end Polar
end
end HeatKernel.ClassicalGroups
