/-
The finite-exception classification on arbitrary Euclidean quotients
by full period lattices, including the zero-dimensional quotient.
-/
import PolarHeat.Peak
import PolarHeat.FlatProducts

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]

theorem flat_sufficiency (h : FlatList L) {t : ℝ} (ht : 0 < t) :
    StrictlyDecreases (flatHeat L t) :=
  flat_strict L ht ((weak_flat_iff _ _).mpr (h.radial (by positivity : 0 < (4 * t)⁻¹)))

theorem flat_iff_infinite : (flatTimes L).Infinite ↔ FlatList L := by
  refine ⟨flat_necessity L, fun h => (Set.Ioi_infinite (0 : ℝ)).mono ?_⟩
  exact fun _ ht => ⟨ht, strict_weak (flat_sufficiency L h ht)⟩

theorem flat_iff_strict : FlatList L ↔ ∀ t : ℝ, 0 < t → StrictlyDecreases (flatHeat L t) := by
  refine ⟨fun h _ => flat_sufficiency L h, fun h => (flat_iff_infinite L).mp ?_⟩
  exact (Set.Ioi_infinite (0 : ℝ)).mono fun t ht => ⟨ht, strict_weak (h t ht)⟩

/-- The full dichotomy, with the same positive-time quantifiers and
metric segments in both directions. -/
theorem flat_classification :
    (FlatList L ∧ ∀ t : ℝ, 0 < t → StrictlyDecreases (flatHeat L t)) ∨
    (¬ FlatList L ∧ {t | 0 < t ∧ Decreases (flatHeat L t)}.Finite) := by
  by_cases h : FlatList L
  · exact Or.inl ⟨h, (flat_iff_strict L).mp h⟩
  exact Or.inr ⟨h, flat_exceptions L h⟩
end
end PolarHeat
