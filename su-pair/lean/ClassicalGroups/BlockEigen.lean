/-
The radial moment coordinates hold in every compatible eigenframe,
with arbitrary real angles and with their full multiplicities.
-/
import ClassicalGroups.PairDrift
import ClassicalGroups.Classical

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

variable {r e : ℕ} {T : Anti E}

theorem eigen_adjoint {P : group T} {x : E} {u : ℝ}
    (h : rep P x = cis u • x) : star (rep P) x = conj (cis u) • x := by
  apply P.val.injective
  change rep P (star (rep P) x) = rep P _
  rw [← mul_apply_eq_comp,rep_right,one_apply_eq_self,map_smul,h,smul_smul,
    ← cis_neg,← cis_add,neg_add_cancel,cis_zero,one_smul]

theorem B_eigen {P : group T} {x : E} {u : ℝ} (h : rep P x = cis u • x) :
    B P x = (point u:ℂ) • x := by
  rw [B,blockOp,two_smul]
  simp only [_root_.smul_apply,_root_.add_apply,one_apply_eq_self,h,eigen_adjoint h]
  rw [← add_smul,Complex.add_conj,cis_re]
  have he : x+x = (2:ℂ) • x := (two_smul _ _).symm
  rw [he,← add_smul,smul_smul]
  congr 1
  unfold point
  push_cast
  ring

omit [FiniteDimensional ℂ E] in
theorem pow_eigen {A : Op E} {x : E} {z : ℂ} (h : A x = z • x) (k : ℕ) :
    (A^k) x = z^k • x := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_apply_eq_comp,ih,map_smul,h,smul_smul,pow_succ]

theorem moment_rotate (b : Frame T r e) (θ : Coord r) (k : ℕ) :
    moment (b.rotate θ) k = pS (Family.coords θ) k + e/2 := by
  have he (i : Axis r e) :
      ⟪b.b i,(B (b.rotate θ) ^ k) (b.b i)⟫_ℂ = (point (doubled e θ i) : ℂ) ^ k := by
    rw [pow_eigen (B_eigen (P := b.rotate θ) (b.rotate_apply θ i)),inner_smul_right,
      inner_of_unit (b.b.orthonormal.norm_eq_one _),mul_one]
  rw [moment,tr_basis _ b.b,Complex.re_sum]
  simp only [he,← Complex.ofReal_pow,Complex.ofReal_re,Fintype.sum_sum_type,doubled,
    Sum.elim_inl,Sum.elim_inr,point_even,point_zero,one_pow,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,pS,Family.coords,Function.comp_apply]
  ring

namespace Model

variable (M : Model E)

theorem moment_angles (P Q : M.El) : moment (P⁻¹ * Q) = liftS M.G (Family.coords (M.angles P Q)) := by
  have he : (M.frame P Q).rotate (M.angles P Q) = P⁻¹ * Q :=
    (eq_inv_mul_iff_mul_eq).mpr (M.rotate_angles P Q)
  rw [← he]
  exact funext (moment_rotate _ _)

end Model
end Polar
end
end HeatKernel.ClassicalGroups
