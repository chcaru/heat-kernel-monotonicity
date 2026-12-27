/-
Every special unitary matrix admits traceless turns. The argument of an
eigenvalue may use a branch cut since the spectrum of a matrix is finite.
The normalized wrapped Gaussian consequently defines a class function.
-/
import FirstFoot.Logarithms
import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Minpoly

open Matrix Finset Complex
open scoped Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Turns
noncomputable section

variable {n : ℕ} {M : Mat n} {u v : Fin n → ℝ}

/-- Finite-spectrum version of the functional calculus argument in
Unitary.expUnitary_argSelfAdjoint. No restriction on the eigenvalue -1. -/
theorem finite_exp {A : Type*} [CStarAlgebra A] (g : unitary A)
    (hf : (spectrum ℂ (g : A)).Finite) :
    ∃ X : A, star X = -X ∧ NormedSpace.exp X = (g : A) := by
  let H := Unitary.argSelfAdjoint g
  refine ⟨I • (H : A),?_,?_⟩
  · rw [star_smul,H.property.star_eq]
    simp
  · have : ContinuousOn Complex.arg (spectrum ℂ (g : A)) := hf.continuousOn _
    change NormedSpace.exp (I • (Unitary.argSelfAdjoint g : A)) = _
    rw [Unitary.argSelfAdjoint_coe,← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ),
      ← cfc_comp_smul ..,← cfc_comp' ..]
    conv_rhs => rw [← cfc_id' ℂ (g : A)]
    refine cfc_congr fun z hz => ?_
    have hn := spectrum.norm_eq_one_of_unitary g.2 hz
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hn,ofReal_one,one_mul] at h
    simpa only [Function.comp_apply,smul_eq_mul,mul_comm I,← Complex.exp_eq_exp_ℂ] using h

theorem det_point (v : Fin n → ℝ) : (point v).det = phase (∑ i, v i) := by
  rw [point,det_diagonal]
  simp only [Function.comp_apply,phase,← Complex.exp_sum,← Finset.sum_mul,ofReal_sum]

theorem subtract_winding (hd : (point v).det = 1) :
    ∃ u : Fin n → ℝ, (∑ i, u i) = 0 ∧ point u = point v := by
  rcases isEmpty_or_nonempty (Fin n) with h | hn
  · exact ⟨v,by simp,rfl⟩
  let i : Fin n := Classical.choice hn
  obtain ⟨k,hk⟩ := (same_phase (x := 0) (y := ∑ j, v j)).mp
    (by rw [← det_point,hd]; simp [phase])
  rw [zero_add] at hk
  let u : Fin n → ℝ := fun j => v j - if j = i then (k:ℝ) else 0
  refine ⟨u,?_,?_⟩
  · simp [u,Finset.sum_sub_distrib,hk]
  rw [point,point]
  congr 1
  funext j
  by_cases hj : j = i
  · apply same_phase.mpr
    exact ⟨-k,by simp [u,hj,sub_eq_add_neg]⟩
  simp [u,hj]

def Coordinates (M : Mat n) (u : Fin n → ℝ) : Prop :=
  (∑ i, u i) = 0 ∧ ∃ U : unitary (Mat n), M * (U : Mat n) = (U : Mat n) * point u

set_option maxHeartbeats 800000 in
theorem coordinates (hM : M ∈ specialUnitaryGroup (Fin n) ℂ) :
    ∃ u, Coordinates M u := by
  obtain ⟨hm,hd⟩ := mem_specialUnitaryGroup_iff.mp hM
  letI : CStarAlgebra (Mat n) := {}
  let g : unitary (Mat n) := ⟨M,hm⟩
  obtain ⟨X,hx,he⟩ := finite_exp (A := Mat n) g (Matrix.finite_spectrum (g : Mat n))
  change NormedSpace.exp X = M at he
  obtain ⟨v,U,rfl⟩ := decompose hx
  have hu : M * (U : Mat n) = (U : Mat n) * point v := by
    rw [← he,exp_conj,mul_assoc _ (star (U : Mat n)) (U : Mat n),
      Unitary.coe_star_mul_self,mul_one]
  have hdet := congrArg Matrix.det hu
  rw [det_mul,det_mul,hd,one_mul] at hdet
  have hU : IsUnit (U : Mat n) := (Unitary.toUnits U).isUnit
  have hv : (point v).det = 1 := by
    apply mul_left_cancel₀ ((isUnit_iff_isUnit_det _).mp hU).ne_zero
    rw [mul_one]
    exact hdet.symm
  obtain ⟨w,hw,hw'⟩ := subtract_winding hv
  exact ⟨w,hw,U,by rw [hw',hu]⟩

theorem coordinate_value (T : ℝ) (hu : Coordinates M u) (hv : Coordinates M v) :
    Lattice.wrap T u = Lattice.wrap T v := by
  obtain ⟨h₁,U,hU⟩ := hu
  obtain ⟨h₂,V,hV⟩ := hv
  have ha : point u * star (U : Mat n) = star (U : Mat n) * M := by
    have h : star (U : Mat n) * M * (U : Mat n) = point u := by
      rw [mul_assoc,hU,← mul_assoc,Unitary.coe_star_mul_self,one_mul]
    rw [← h,mul_assoc,U.property.2,mul_one]
  apply wrap_conjugate T h₁ h₂ (star U * V)
  change point u * (star (U : Mat n) * (V : Mat n)) =
    star (U : Mat n) * (V : Mat n) * point v
  rw [← mul_assoc,ha,mul_assoc,hV,mul_assoc]

end
end HeatKernel.FirstFoot.Turns
