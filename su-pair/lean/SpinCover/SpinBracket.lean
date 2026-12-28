/-
The Clifford commutator has the prescribed infinitesimal vector action.
-/
import SpinCover.SpinVelocity

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

theorem term_commutator (X : Tangent n) (i : Fin n) (x : Plane n) :
    gamma (X.val (e i)) * L i * gamma x - gamma x * (gamma (X.val (e i)) * L i) =
      (2*x i) • gamma (X.val (e i)) + (2*X.val x i) • L i := by
  have h := clifford (X.val (e i)) x (to_real X _ (e_fixed i))
  rw [skew_inner,mul_neg,neg_smul] at h
  have hh := congrArg (fun A => A * L i) h
  have kk := congrArg (fun A => gamma (X.val (e i)) * A) (L_gamma i x)
  simp only [add_mul,mul_add,neg_mul,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,
    ← mul_assoc] at hh kk ⊢
  rw [← kk,← neg_eq_iff_eq_neg.mpr hh]
  abel

theorem vector_action (X : Tangent n) (x : Plane n) :
    velocity X * gamma x - gamma x * velocity X = gamma (X.val x) := by
  have h (v : Plane n) : ∑ i, (2 * v i) • L i = (2:ℂ) • gamma v := by
    simp only [gamma_sum,smul_sum,smul_smul]
  have k : ∑ i, (2*x i) • gamma (X.val (e i)) = (2:ℂ) • gamma (X.val x) := by
    conv_rhs => rw [← basis_sum x,map_sum,map_sum,smul_sum]
    simp only [map_smul,smul_smul]
  rw [velocity_eq,smul_mul_assoc,mul_smul_comm,← smul_sub,sum_mul,mul_sum,← sum_sub_distrib]
  simp only [term_commutator,sum_add_distrib,k,h,← add_smul,smul_smul]
  norm_num
end
end HeatKernel.Spin
