/-
The transpose has the same trace and reverses products. The Lie
algebra is the skew-adjoint part fixed by the twist.
-/
import ClassicalGroups.Twist

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open InnerProductSpace

namespace Anti

variable [FiniteDimensional ℂ E] (T : Anti E)

@[simp] theorem twist_star (A : Op E) : T.twist (star A) = star (T.twist A) := by
  apply T.twist_ext
  intro x
  apply ext_inner_left ℂ
  intro y
  obtain ⟨z,rfl⟩ := T.onto y
  simp only [T.twist_act,T.form,ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

@[simp] theorem tr_twist (A : Op E) : tr (T.twist A) = conj (tr A) := by
  let b := stdOrthonormalBasis ℂ E
  change tr (T.twistMap A) = _
  rw [← rank_sum A b,map_sum,map_sum,map_sum,map_sum]
  exact sum_congr rfl fun i _ => by
    change tr (T.twist _) = _
    rw [twist_rank,tr_rank,tr_rank,T.form]

def dual : Op E →ₗ[ℂ] Op E where
  toFun A := T.twist (star A)
  map_add' A B := by simp
  map_smul' c A := by simp

theorem dual_def (A : Op E) : T.dual A = T.twist (star A) := rfl

@[simp] theorem dual_dual (A : Op E) : T.dual (T.dual A) = A := by simp [dual_def]

@[simp] theorem tr_dual (A : Op E) : tr (T.dual A) = tr A := by simp [dual_def]

@[simp] theorem dual_mul (A B : Op E) : T.dual (A * B) = T.dual B * T.dual A := by
  simp [dual_def]

@[simp] theorem dual_star (A : Op E) : T.dual (star A) = star (T.dual A) := by
  simp [dual_def]

@[simp] theorem dual_rank (x y : E) :
    T.dual (rankOne ℂ x y) = rankOne ℂ (T y) (T x) := by
  rw [dual_def,ContinuousLinearMap.star_eq_adjoint,adjoint_rankOne,twist_rank]

def lie : Submodule ℝ (Op E) where
  carrier := {A | star A = -A ∧ T.twist A = A}
  zero_mem' := ⟨by simp, T.twistMap.map_zero⟩
  add_mem' := by
    rintro A B ⟨ha,hb⟩ ⟨hc,hd⟩
    exact ⟨by simp [ha,hc,add_comm],by simp [hb,hd]⟩
  smul_mem' := by
    rintro c A ⟨ha,hb⟩
    exact ⟨by simp [ha],by simp [hb]⟩

variable {T} {X Y : Op E}

theorem skew (h : X ∈ T.lie) : star X = -X := h.1
theorem fixed (h : X ∈ T.lie) : T.twist X = X := h.2
theorem skew_dual (h : X ∈ T.lie) : T.dual X = -X := by rw [dual_def,skew h,twist_neg,fixed h]

theorem tr_real {A : Op E} (h : T.twist A = A) : conj (tr A) = tr A := by
  rw [← T.tr_twist,h]

theorem tr_zero (h : X ∈ T.lie) : tr X = 0 := by
  have he := tr_real (fixed h)
  rw [← tr_star,skew h,map_neg] at he
  exact neg_eq_self.mp he
end Anti

end Polar
end
end HeatKernel.ClassicalGroups
