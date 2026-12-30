/-
Equality of the image lattice with D₄, hence also equality of covolumes.
-/
import PolarHeat.DoubleRotationScale

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open scoped ContDiff

variable {b : Fin 4 → V}
namespace Chart

theorem double_image (h : Chart r b) :
    Submodule.map ((doubleRotation r b).restrictScalars ℤ) (half b) = even b := by
  rw [grid_eq,half,half,cube,cube,Submodule.map_sup,Submodule.map_span,Submodule.map_span,
    ← Set.range_comp,Set.image_singleton]
  have he : (doubleRotation r b).restrictScalars ℤ ∘ b = blocks b := funext h.double_axis
  rw [he]
  simp [LinearMap.restrictScalars_apply,map_sum,h.double_axis]

theorem double_rotation (h : Chart r b) :
    ∃ T : V ≃ₗ[ℝ] V, (∀ i, T (b i) = blocks b i) ∧ (∀ x, ‖T x‖ ^ 2 = 2 * ‖x‖ ^ 2) ∧
      Submodule.map (T.toLinearMap.restrictScalars ℤ) (half b) = even b := by
  let A := doubleRotation r b
  let B := fun x => (2:ℝ)⁻¹ • A x
  have hl : Function.LeftInverse B A := fun x => by
    simp only [A,B,h.double_square,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  have hr : Function.RightInverse B A := fun x => by
    simp only [A,B,map_smul,h.double_square,inv_smul_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  exact ⟨LinearEquiv.ofBijective A ⟨hl.injective,hr.surjective⟩,
    h.double_axis,h.double_scale,h.double_image⟩

end Chart
end
end PolarHeat.ClassicalType
