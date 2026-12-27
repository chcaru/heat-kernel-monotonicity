/-
Adapt a Parseval frame to a chosen unit direction. Append that
direction to the orthogonal projections of all original vectors.
-/
import MetricHeat.Dimension
import MatrixHeat.Equation

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MetricHeat
variable {X Y : Mat n} {ι : Type} [Fintype ι] {B : ι → Mat n}

def perpendicular (X : Mat n) : Mat n →ₗ[ℝ] Mat n :=
  LinearMap.id - (measureAlong X).smulRight X

theorem perpendicular_apply (X Y : Mat n) :
    perpendicular X Y = Y - pairing X Y • X := rfl

theorem perpendicular_tangent (hX : Tangent X) (hY : Tangent Y) :
    Tangent (perpendicular X Y) :=
  (directions n).sub_mem hY ((directions n).smul_mem (pairing X Y) hX)

theorem perpendicular_pair (X Y Z : Mat n) :
    pairing Y (perpendicular X Z) = pairing Y Z - pairing X Z * pairing X Y := by
  change measureAlong Y (perpendicular X Z) = _
  rw [perpendicular_apply,map_sub,map_smul,smul_eq_mul,pairing_symm X Y]
  rfl

def adapted (X : Mat n) (B : ι → Mat n) : Option ι → Mat n
  | none => X
  | some i => perpendicular X (B i)

theorem adapted_frame (h : Frame B) (hX : Tangent X) (hn : pairing X X = 1) :
    Frame (adapted X B) := by
  constructor
  · rintro (_|i)
    · exact hX
    exact perpendicular_tangent hX (h.tangent i)
  intro Y hY
  have hs Z (hZ : Tangent Z) := congrArg (perpendicular X) (h.reconstruct Z hZ)
  simp only [map_sum,map_smul] at hs
  have he : perpendicular X X = 0 := by rw [perpendicular_apply,hn,one_smul,sub_self]
  rw [Fintype.sum_option]
  simp only [adapted,perpendicular_pair,sub_smul,mul_comm _ (pairing X Y),← smul_smul,
    sum_sub_distrib,← smul_sum,hs Y hY,hs X hX,he,smul_zero,sub_zero]
  rw [perpendicular_apply,pairing_symm X Y]
  abel

theorem unit_projection (hX : Tangent X) (hp : 0 < cost X) :
    ∃ Y, Tangent Y ∧ pairing Y Y = 1 ∧ X = √(cost X) • Y := by
  let R := √(cost X)
  have hr : 0 < R := sqrt_pos_of_pos hp
  refine ⟨R⁻¹ • X,(directions n).smul_mem _ hX,?_,?_⟩
  · rw [pairing_smul,pairing_smul,show pairing X X = R^2 from (Real.sq_sqrt hp.le).symm]
    field_simp
  exact (smul_inv_smul₀ hr.ne' X).symm

end
end HeatKernel.FirstFoot.CommonRay
