/-
Conjugate a transvection by a quarter-turn displacement to obtain the whole root isotropy flow.
-/
import PolarHeat.RootPlane

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] (i : M.Root F)

variable {z : T} (hz : z ∈ M.joint i.1)

open Real
include hz

theorem three_translations (t : ℝ) :
    let v := (π/2) • M.normal h i
    flow (M.rotationGen h i z) t =
      M.travel v * M.travel (t • z) * M.travel (-(v : T)) := by
  intro v
  have hv : ⟪M.weight h i,v⟫ = π/2 := by
    rw [show v = (π/2) • M.normal h i from rfl,real_inner_smul_right,M.normal_inner,mul_one]
  have he := M.transported_generator h i hz v
  rw [hv,cos_pi_div_two,sin_pi_div_two,zero_smul,one_smul,zero_add] at he
  let U := M.travel v
  have hm := M.unitary (M.travel_mem v)
  have hc : SemiconjBy U (t • M.P z) (t • M.rotationGen h i z) := by
    rw [SemiconjBy,← he,mul_smul_comm,smul_mul_assoc]
    unfold U
    rw [← mul_assoc,← mul_assoc,hm.1,one_mul]
  letI := NormedAlgebra.restrictScalars ℚ ℝ (H →L[ℝ] H)
  have he' : U * flow (M.P z) t = flow (M.rotationGen h i z) t * U := hc.exp_right.eq
  rw [M.travel_smul,M.travel_neg,he',mul_assoc,hm.1,mul_one]

end SymmetricPair
end
end PolarHeat
