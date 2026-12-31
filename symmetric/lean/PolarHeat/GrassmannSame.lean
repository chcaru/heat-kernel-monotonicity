/-
Oriented frame equivalence is exactly the right action by a special orthogonal change of basis.
-/
import PolarHeat.OrientedGrassmannModel

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

variable {U W : Type} [MetricSpace U] [MetricSpace W]
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {e : T ≃ₗ[ℝ] Tangent s} {p : T → U} {r : ℝ}
    {A B C : Frame s}

theorem Same.action (a : Stiefel A) (b : Stiefel B) :
    Same A B ↔ ∃ R ∈ specialOrthogonalGroup (Fin 3) ℝ, A * R = B := by
  constructor
  · rintro ⟨h,d⟩
    refine ⟨Aᵀ * B,?_,?_⟩
    · rw [Matrix.mem_specialOrthogonalGroup_iff]
      refine ⟨?_,d⟩
      rw [Matrix.mem_orthogonalGroup_iff',transpose_mul,transpose_transpose,Matrix.mul_assoc,
        ← Matrix.mul_assoc A,h,Matrix.mul_assoc,b,Matrix.mul_one,b]
    rw [← Matrix.mul_assoc,h,Matrix.mul_assoc,b,Matrix.mul_one]
  rintro ⟨R,h,rfl⟩
  rw [Matrix.mem_specialOrthogonalGroup_iff] at h
  obtain ⟨h,d⟩ := h
  constructor
  · rw [transpose_mul, Matrix.mul_assoc,← Matrix.mul_assoc R,
      (Matrix.mem_orthogonalGroup_iff _ _).mp h,Matrix.one_mul]
  rw [← Matrix.mul_assoc,a,one_mul,d]

end
end PolarHeat.ThreePlane
