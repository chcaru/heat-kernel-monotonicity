/-
Remove the half translations from the differential. Commuting directions are fixed pointwise.
-/
import PolarHeat.BracketExponential

open Filter NormedSpace
open scoped Topology ContDiff

namespace PolarHeat.MatrixFlow
noncomputable section

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
variable {A B C : R} {r : ℝ}

def middle (A : R) : R →ₗ[ℝ] R :=
  let D := fderiv ℝ NormedSpace.exp A
  let U := flow A (-(1/2))
  { toFun := fun B => U * D B * U
    map_add' := by intro x y;rw [map_add,mul_add,add_mul]
    map_smul' := by intro t x;rw [map_smul,mul_smul_comm,smul_mul_assoc];rfl }

omit [CompleteSpace R] in
lemma middle_eq (A B : R) : middle A B = flow A (-(1/2)) * fderiv ℝ NormedSpace.exp A B *
    flow A (-(1/2)) := rfl

lemma middle_comm (h : Commute A B) : middle A B = B := by
  letI := NormedAlgebra.restrictScalars ℚ ℝ R
  have ha : HasDerivAt (fun t : ℝ => A + t • B) B 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const B).const_add A
  have hb := (smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt 0 ha
  have ht : NormedSpace.exp ∘ (fun t : ℝ => A + t • B) = fun t => exp A * flow B t := by
    funext t;exact exp_add_of_commute (h.smul_right t)
  rw [ht,zero_smul,add_zero] at hb
  have hc := hb.unique ((init B).const_mul (exp A))
  have hd : Commute (flow A (-(1/2))) B := (h.smul_left _).exp_left
  rw [middle_eq,hc,← finish,← mul_assoc,← product,mul_assoc,← hd.eq,← mul_assoc,
    ← product,show -(1/2:ℝ)+1+ -(1/2)=0 by norm_num,start,one_mul]

end
end PolarHeat.MatrixFlow
