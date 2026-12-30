/-
Transport nearest representatives and uniqueness along compatible period identifications.
-/
import PolarHeat.SheetGeometry

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : V ≃ₗᵢ[ℝ] W} {Λ : Submodule ℤ V} {L : Submodule ℤ W}
    {X : Type} [MetricSpace X]

variable (c : ∀ v, v ∈ Λ ↔ A v ∈ L) {x v : V}
include c

theorem matched_nearest : Nearest L (A x) (A v) ↔ Nearest Λ x v := by
  constructor
  · rintro ⟨hv,h⟩
    refine ⟨(c _).mpr hv,fun y hy => ?_⟩
    simpa [← map_sub] using h (A y) ((c y).mp hy)
  rintro ⟨hv,h⟩
  refine ⟨(c _).mp hv,fun y hy => ?_⟩
  obtain ⟨y,rfl⟩ := A.surjective y
  simpa [← map_sub] using h y ((c _).mpr hy)

theorem InCell.matched (h : InCell Λ x) : InCell L (A x) := by
  simpa [InCell] using (matched_nearest c).mpr h

theorem matched_single (h : Single Λ x) : Single L (A x) := by
  obtain ⟨z,hz,hu⟩ := h
  refine ⟨A z,(matched_nearest c).mpr hz,?_⟩
  intro y hy
  obtain ⟨y,rfl⟩ := A.surjective y
  exact congrArg A (hu y ((matched_nearest c).mp hy))
end
end PolarHeat
