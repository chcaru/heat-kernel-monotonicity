/-
Conjugation invariance, and the exponential image of the off-diagonal radical at an involution.
-/
import ClassicalGroups.PolarRadical

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Polar
noncomputable section

open Matching FirstFoot.MetricHeat
open scoped ComplexConjugate InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {T : Anti E}


theorem conj_trace (g : group T) (X : Op E) :
    tr (rep g * X * rep g⁻¹) = tr X := by
  rw [tr_mul,← mul_assoc,rep_inv,rep_left,one_mul]

theorem conj_block (g P : group T) :
    B (g*P*g⁻¹) = rep g * B P * rep g⁻¹ := by
  simp only [B,blockOp,rep_mul,rep_inv,star_mul,star_star,two_smul,mul_smul_comm,smul_mul_assoc,
    mul_add,add_mul,mul_one,rep_right,mul_assoc]

theorem conj_moment (g P : group T) (k : ℕ) :
    moment (g*P*g⁻¹) k = moment P k := by
  have h (j : ℕ) : B (g*P*g⁻¹)^j = rep g * B P^j * rep g⁻¹ := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ,ih,conj_block,pow_succ]
      simp only [mul_assoc]
      rw [← mul_assoc (rep g⁻¹),rep_inv,rep_left,one_mul]
  rw [moment,moment,h,conj_trace]

theorem Model.conj_heat (M : Model E) {t : ℝ} (ht : 0 < t) (g P : M.El) :
    M.heat t 1 (g*P*g⁻¹) = M.heat t 1 P := by
  have he : M.data (g*P*g⁻¹) = M.data P := by
    funext i
    simp only [data,summary,conj_moment]
  rw [M.heat_lift ht,M.heat_lift ht,inv_one,one_mul,one_mul,he]

theorem off_exponential {P : group T} (hp : P * P = 1) {X : Op E} (hx : X ∈ T.lie)
    (ho : Off P X) : rep P * NormedSpace.exp X ∈ rep '' {Q : group T | Q * Q = 1} := by
  obtain ⟨Q,hQ⟩ := exp_mem hx
  have hv : rep P * NormedSpace.exp X * rep P = NormedSpace.exp (-X) := by
    have he := (embedded T).conj_exp P X
    have hi : P⁻¹ = P := inv_eq_of_mul_eq_one_left hp
    change NormedSpace.exp (rep P * X * rep P⁻¹) = rep P * NormedSpace.exp X * rep P⁻¹ at he
    rw [hi,show rep P * X * rep P = -X from ho] at he
    exact he.symm
  refine ⟨P*Q,?_,by rw [rep_mul,hQ]⟩
  apply rep_injective
  simp only [rep_mul,hQ,rep_one]
  letI : NormedAlgebra ℚ (Op E) := NormedAlgebra.restrictScalars ℚ ℝ (Op E)
  rw [← mul_assoc,hv,← NormedSpace.exp_add_of_commute (Commute.refl X).neg_left,
    neg_add_cancel,NormedSpace.exp_zero]
end
end HeatKernel.ClassicalGroups.Polar
