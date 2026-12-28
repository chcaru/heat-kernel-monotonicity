/-
Lift the real orthogonal velocity algebra to infinitesimal Clifford rotations.
-/
import SpinCover.SpinDouble

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

abbrev Tangent (n : ℕ) := ↥(realForm n).lie

theorem to_real (X : Tangent n) (x : Plane n) (hx : realForm n x = x) :
    realForm n (X.val x) = X.val x := by
  rw [← Anti.twist_act,Anti.fixed X.property,hx]

theorem e_get (i : Fin n) (x : Plane n) : ⟪e i,x⟫_ℂ = x i := by
  simp [e,EuclideanSpace.inner_single_left]

theorem skew_inner (X : Tangent n) (i : Fin n) (x : Plane n) :
    ⟪X.val (e i),x⟫_ℂ = -(X.val x) i := by
  have h : ⟪star X.val (e i),x⟫_ℂ = ⟪e i,X.val x⟫_ℂ :=
    ContinuousLinearMap.adjoint_inner_left X.val x (e i)
  rw [Anti.skew X.property, neg_apply,inner_neg_left,e_get] at h
  exact neg_eq_iff_eq_neg.mp h

theorem zero_diag (X : Tangent n) (i : Fin n) : X.val (e i) i = 0 := by
  have h : conj ((X.val (e i)) i) = X.val (e i) i :=
    congrArg (fun v : Plane n => v i) (to_real X (e i) (e_fixed i))
  have k := inner_conj_symm (𝕜 := ℂ) (X.val (e i)) (e i)
  rw [e_get,h,skew_inner] at k
  apply (mul_eq_zero.mp (show (2:ℂ) * (X.val (e i) i) = 0 by
    rw [two_mul]; exact add_eq_zero_iff_eq_neg.mpr k)).resolve_left
  norm_num

def velocity : Tangent n →ₗ[ℝ] Op (AlgebraSpace n) where
  toFun X := (1/4:ℂ) • ∑ i, gamma (X.val (e i)) * L i
  map_add' X Y := by simp [add_mul,sum_add_distrib,smul_add]
  map_smul' a X := by
    simp only [Submodule.coe_smul_of_tower,smul_apply,
      show ∀ v : Plane n, gamma (a • v) = a • gamma v from fun v => (gamma.restrictScalars ℝ).map_smul a v,smul_mul_assoc,← smul_sum,RingHom.id_apply,smul_comm a]

theorem velocity_eq (X : Tangent n) :
    velocity X = (1/4:ℂ) • ∑ i, gamma (X.val (e i)) * L i := rfl

theorem velocity_skew (X : Tangent n) : star (velocity X) = -velocity X := by
  rw [velocity_eq,star_smul,star_sum,← smul_neg,← sum_neg_distrib]
  simp only [star_div₀,star_one,star_ofNat]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [star_mul,L_self,gamma_star,to_real X _ (e_fixed i)]
  apply eq_neg_of_add_eq_zero_left
  rw [L_gamma,zero_diag,mul_zero,zero_smul]

theorem velocity_real (X : Tangent n) :
    (realStructure n).twist (velocity X) = velocity X := by
  rw [velocity_eq,Anti.twist_smul,
    show (realStructure n).twist = (realStructure n).twistMap from rfl,map_sum]
  simp only [map_div₀,map_one,map_ofNat]
  congr 1
  apply sum_congr rfl
  intro i _
  change (realStructure n).twist _ = _
  rw [Anti.twist_mul,gamma_twist,to_real X _ (e_fixed i),← gamma_e i,gamma_twist,e_fixed]

theorem velocity_mem (X : Tangent n) : velocity X ∈ (realStructure n).lie :=
  ⟨velocity_skew X,velocity_real X⟩

theorem velocity_comm (X : Tangent n) (i : Fin n) : velocity X * R i = R i * velocity X := by
  rw [velocity_eq,smul_mul_assoc,mul_smul_comm,sum_mul,mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [mul_assoc,commuting,← mul_assoc,gamma_R,mul_assoc]
end
end HeatKernel.Spin
