/-
Mirror equality is precisely equality of projection matrices.
-/
import PolarHeat.GrassmannMatrixSystem
import PolarHeat.GrassmannOrthonormalFrame

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

variable {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    (e : T ≃ₗ[ℝ] Tangent s)

variable {A B : Op (Space s)}

theorem mirror_eq (ha : A ∈ unitary (Op (Space s))) (hb : B ∈ unitary (Op (Space s))) :
    (system e).mirror A = (system e).mirror B ↔ frame A * (frame A)ᵀ = frame B * (frame B)ᵀ := by
  rw [← mat_inj.eq_iff,CartanMatrix.System.mirror,CartanMatrix.System.mirror,
    mat_mul,mat_mul,mat_star,mat_mul,mat_mul,mat_star]
  have he : mat (system e).S = pole s := mat_oper _
  rw [he,conjugated_pole ha,conjugated_pole hb,sub_left_inj]
  exact (smul_right_injective (Full s) (two_ne_zero (α := ℝ))).eq_iff

lemma stabilized (ha : A ∈ unitary (Op (Space s))) (hc : Commute A (system e).S) :
    frame A * (frame A)ᵀ = first s * (first s)ᵀ := by
  simpa only [frame_one] using (mirror_eq e ha (one_mem _)).mp
    (((system e).commutes ha).mp hc |>.trans (system e).mirror_zero.symm)

end ThreePlane
end
end PolarHeat
