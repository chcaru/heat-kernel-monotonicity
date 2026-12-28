/-
The product of two unit vectors has determinant one in the regular action.
-/
import SpinCover.SpinRoot

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

variable {u v x : Plane n}

def det (P : Op (AlgebraSpace n)) := LinearMap.det P.toLinearMap

theorem det_prod (P Q : Op (AlgebraSpace n)) : det (P*Q) = det P * det Q :=
  LinearMap.det_comp _ _

theorem det_id : det (1 : Op (AlgebraSpace n)) = 1 := LinearMap.det_id

theorem scalar_det (z : ℂ) :
    det (z • (1 : Op (AlgebraSpace n))) = z^(2^n) := by
  change LinearMap.det (z • (LinearMap.id : AlgebraSpace n →ₗ[ℂ] AlgebraSpace n)) = _
  rw [LinearMap.det_smul,LinearMap.det_id,mul_one,finrank_euclideanSpace,
    Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]

theorem vector_nonzero (h : realForm n x = x) (hne : x ≠ 0) : det (gamma x) ≠ 0 := by
  have hs := clifford x x h
  rw [← two_smul ℂ,mul_smul] at hs
  have hu := smul_right_injective _ (by norm_num : (2:ℂ) ≠ 0) hs
  have ht := congrArg det hu
  rw [det_prod,scalar_det,inner_self_eq_norm_sq_to_K,RCLike.ofReal_eq_complex_ofReal] at ht
  intro he
  rw [he,zero_mul] at ht
  exact pow_ne_zero _ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr hne))) ht.symm

theorem two_det (hn : 0 < n) (hu : UnitVector u) (hv : UnitVector v) :
    det (gamma u * gamma v) = 1 := by
  by_cases h : u + v = 0
  · rw [eq_neg_of_add_eq_zero_left h,map_neg,neg_mul,hv.sq,← neg_one_smul ℂ (1:Op _),
      scalar_det,((even_two.pow_of_ne_zero hn.ne')).neg_one_pow]
  have hnz := vector_nonzero (show realForm n (u+v) = u+v by
    rw [(realForm n).add,hu.fixed,hv.fixed]) h
  have hx : gamma u * gamma (u+v) = gamma (u+v) * gamma v := by
    rw [map_add,mul_add,add_mul,hu.sq,hv.sq,add_comm]
  have hh := congrArg det hx
  rw [det_prod,det_prod,mul_comm (det (gamma (u+v)))] at hh
  rw [det_prod,mul_right_cancel₀ hnz hh,← det_prod,hv.sq,det_id]

theorem two_action (hn : 0 < n) (hu : UnitVector u) (hv : UnitVector v) :
    ∃ a : Blades n, rep a = gamma u * gamma v := by
  apply (rep_range (T := realStructure n) _).mpr
  refine ⟨?_,?_,?_,two_det hn hu hv⟩
  · rw [star_mul,gamma_star,gamma_star,hv.fixed,hu.fixed,
      mul_assoc,← mul_assoc (gamma u),hu.sq,one_mul,hv.sq]
  · rw [star_mul,gamma_star,gamma_star,hv.fixed,hu.fixed,
      mul_assoc,← mul_assoc (gamma v),hv.sq,one_mul,hu.sq]
  rw [Anti.twist_mul,gamma_twist,gamma_twist,hu.fixed,hv.fixed]
end
end HeatKernel.Spin
