/-
The adjoint of an isometry matrix is the matrix of the inverse isometry.
-/
import PolarHeat.IsometryAction

open Filter Manifold
open scoped RealInnerProductSpace Topology Manifold ContDiff

namespace PolarHeat.Representation.Full
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type} [MetricSpace X] {b : X → H}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (h : Full E b)

open MatrixFlow
variable [FiniteDimensional ℝ H]
    {A B : H →L[ℝ] H}

theorem rep_star (e : X ≃ᵢ X) : star (h.rep e) = h.rep e.symm := by
  apply h.ext
  intro x
  rw [ContinuousLinearMap.star_eq_adjoint,h.apply]
  apply ext_inner_right ℝ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left,← h.inner e (b (e.symm x)) u,h.apply,
    e.apply_symm_apply]

theorem unitary (ha : A ∈ h.group) : A * star A = 1 ∧ star A * A = 1 := by
  obtain ⟨e,rfl⟩ := ha
  rw [h.rep_star]
  constructor
  · apply h.ext
    intro x
    rw [mul_apply_eq_comp,h.apply,h.apply,e.apply_symm_apply]
    rfl
  apply h.ext
  intro x
  rw [mul_apply_eq_comp,h.apply,h.apply,e.symm_apply_apply]
  rfl

theorem star_mem (ha : A ∈ h.group) : star A ∈ h.group := by
  obtain ⟨e,rfl⟩ := ha
  exact ⟨_,(h.rep_star e).symm⟩

end
end PolarHeat.Representation.Full
