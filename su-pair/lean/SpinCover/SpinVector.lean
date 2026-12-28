/-
Vector multiplication, the Clifford relations and reflection in a unit vector.
-/
import SpinCover.SpinScalar

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

abbrev e (i : Fin n) : Plane n := EuclideanSpace.single i 1
abbrev base (n : ℕ) := EuclideanSpace.basisFun (Fin n) ℂ

theorem basis_sum (x : Plane n) : ∑ i, x i • e i = x := by
  simpa only [base,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using
    (base n).sum_repr x

theorem e_inner (i j : Fin n) : ⟪e i,e j⟫_ℂ = if i=j then 1 else 0 :=
  by simpa only [base,EuclideanSpace.basisFun_apply,e] using orthonormal_iff_ite.mp (base n).orthonormal i j

theorem e_fixed (i : Fin n) : realForm n (e i) = e i := by
  ext j
  by_cases hj : j=i <;> simp [e,realForm,hj]

def gamma : Plane n →ₗ[ℂ] Op (AlgebraSpace n) where
  toFun x := ∑ i, x i • L i
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' a x := by simp [mul_smul,smul_sum]

theorem gamma_sum (x : Plane n) : gamma x = ∑ i, x i • L i := rfl

@[simp] theorem gamma_e (i : Fin n) : gamma (e i) = L i := by
  rw [gamma_sum,sum_eq_single i]
  · simp [e]
  · intro j _ hj;simp [e,hj]
  simp

theorem L_gamma (i : Fin n) (x : Plane n) :
    L i * gamma x + gamma x * L i = (2*x i) • (1 : Op (AlgebraSpace n)) := by
  rw [gamma_sum,mul_sum,sum_mul,← sum_add_distrib,sum_eq_single i]
  · simp [L_square,two_mul,add_smul]
  · intro j _ hj
    rw [mul_smul_comm,smul_mul_assoc,anticommuting hj,smul_neg,add_neg_cancel]
  simp

theorem gamma_R (i : Fin n) (x : Plane n) : gamma x * R i = R i * gamma x := by
  simp only [gamma_sum,sum_mul,mul_sum,smul_mul_assoc,mul_smul_comm,commuting]

theorem gamma_star (x : Plane n) : star (gamma x) = gamma (realForm n x) := by
  simp [gamma_sum,star_sum,star_smul,L_self,realForm]

theorem gamma_twist (x : Plane n) :
    (realStructure n).twist (gamma x) = gamma (realForm n x) := by
  have h (i : Fin n) : (realStructure n).twist (L i) = L i :=
    (realStructure n).twist_ext fun x => ((realStructure n).twist_act _ _).trans (L_real i x).symm
  rw [gamma_sum,show (realStructure n).twist = (realStructure n).twistMap from rfl,map_sum,gamma_sum]
  apply sum_congr rfl
  intro i _
  exact ((realStructure n).twist_smul _ _).trans (by rw [h];rfl)

theorem clifford (x y : Plane n) (hx : realForm n x = x) :
    gamma x * gamma y + gamma y * gamma x = (2*⟪x,y⟫_ℂ) • (1 : Op (AlgebraSpace n)) := by
  have h (i) : conj (x i) = x i := congrArg (fun v : Plane n => v i) hx
  rw [gamma_sum x,sum_mul,mul_sum,← sum_add_distrib,PiLp.inner_apply,mul_sum,sum_smul]
  apply sum_congr rfl
  intro i _
  rw [smul_mul_assoc,mul_smul_comm,← smul_add,L_gamma,smul_smul,RCLike.inner_apply,h]
  ring_nf
end
end HeatKernel.Spin
