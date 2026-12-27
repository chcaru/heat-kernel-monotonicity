/-
The adjacent-size three-term relation follows from a single Cramer expansion.
-/
import FirstFoot.WrTable

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Wronskians

variable {n : ℕ}

def functional (B : Fin n → Vec (n+1)) : Vec (n+1) →ₗ[ℝ] ℝ where
  toFun a := det (head a B)
  map_add' a b := by
    have he := Matrix.detRowAlternating.map_update_add (head a B) 0 a b
    rw [replace,replace,replace] at he
    exact he
  map_smul' r a := by
    have he := Matrix.detRowAlternating.map_update_smul (head a B) 0 r a
    rw [replace,replace] at he
    exact he

theorem functional_zero (B : Fin n → Vec (n+1)) (i : Fin n) :
    functional B (B i) = 0 := by
  exact Matrix.det_zero_of_row_eq (M := Matrix.of (head (B i) B)) (Fin.succ_ne_zero i)
    (show head (B i) B i.succ = head (B i) B 0 by rw [rest,first])

def small (B : Fin n → Vec (n+2)) : Vec (n+2) →ₗ[ℝ] ℝ :=
  (functional (strip ∘ B)).comp
    ({ toFun := strip
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : Vec (n+2) →ₗ[ℝ] Vec (n+1))

theorem small_zero (B : Fin n → Vec (n+2)) (i : Fin n) :
    small B (B i) = 0 := functional_zero (strip ∘ B) i

theorem plucker (B : Fin n → Vec (n+2)) (a b c : Vec (n+2))
    (L : Vec (n+2) →ₗ[ℝ] ℝ) (hl : ∀ i, L (B i) = 0) :
    det (head c (head b B)) * L a - det (head c (head a B)) * L b +
      det (head b (head a B)) * L c = 0 := by
  have he := congrArg L (cramer (head c (head b B)) a)
  rw [map_smul,map_sum,Fin.sum_univ_succ,Fin.sum_univ_succ] at he
  simp only [replace_next,replace,first,rest,map_smul,hl,mul_zero,sum_const_zero,
    add_zero,smul_eq_mul] at he
  rw [alternate a b] at he
  linear_combination he

theorem adjacent (B : Fin n → Vec (n+2)) (a b c : Vec (n+2)) :
    det (head c (head b B)) * det (head (strip a) (strip ∘ B)) -
      det (head c (head a B)) * det (head (strip b) (strip ∘ B)) +
      det (head b (head a B)) * det (head (strip c) (strip ∘ B)) = 0 :=
  plucker B a b c (small B) (small_zero B)

end Wronskians

end
end HeatKernel.FirstFoot
