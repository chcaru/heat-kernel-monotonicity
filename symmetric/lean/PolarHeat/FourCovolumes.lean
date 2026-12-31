/-
The orthogonal block transformation maps the dual grid onto the even grid, multiplying volume by four.
-/
import PolarHeat.ParityCovolumes
import PolarHeat.FourSimilarity

open MeasureTheory Finset Module
open scoped RealInnerProductSpace

namespace PolarHeat.ClassicalType
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} {f : Fin (n+1) → V} {r : ℝ} {x y : V}
    {L M : Submodule ℤ V}

open PDE

variable [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

open ZLattice

theorem Chart.transformed_grid {b : Fin 4 → V} (h : Chart r b) :
    ∃ T : V ≃ₗ[ℝ] V, (∀ i, T (b i) = blocks b i) ∧ (∀ x, ‖T x‖ ^ 2 = 2 * ‖x‖ ^ 2) ∧
      let L := Submodule.map (T.toLinearMap.restrictScalars ℤ) (half b)
      L = even b ∧ 0 < covolume (half b) volume ∧
      covolume L volume = covolume (even b) volume ∧
      covolume L volume = 4 * covolume (half b) volume := by
  obtain ⟨T,ha,hb,hc⟩ := h.double_rotation
  obtain ⟨hp,he,ht⟩ := h.covolumes
  refine ⟨T,ha,hb,hc,hp,congrArg (fun L => covolume L volume) hc,?_⟩
  rw [hc,he,ht]
  ring

end
end PolarHeat.ClassicalType
