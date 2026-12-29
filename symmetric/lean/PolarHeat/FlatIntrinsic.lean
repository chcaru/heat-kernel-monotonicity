/-
Intrinsic heat on arbitrary compact flat tori exists, and obeys the same strict-or-finite classification.
-/
import PolarHeat.FlatControl
import PolarHeat.WalkLimit
import PolarHeat.TimeQuantifiers
import PolarHeat.FlatTheorem

open Finset Real Filter
open scoped Topology

namespace PolarHeat.FlatLaw
noncomputable section

open scoped RealInnerProductSpace


open Module MeasureTheory

variable {ι : Type} [Fintype ι]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (b : Basis ι ℝ V) {s t : ℝ}


theorem intrinsic [MeasurableSpace (Flat (periods b))] [BorelSpace (Flat (periods b))] :
    Walk.Heat (heat b) := by
  classical
  haveI : CompactSpace (Flat (periods b)) := (coords b).symm.compactSpace
  have h := uniform b
  exact h.heat (kernel b) ((control b).error (kernel b) one_pos h (tail b))

variable (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]

omit [MeasurableSpace V] [BorelSpace V] in
lemma compact : CompactSpace (Flat L) := by
  obtain ⟨d,B,rfl⟩ := basis_of_periods L
  exact (coords B).symm.compactSpace

variable [MeasurableSpace (Flat L)] [BorelSpace (Flat L)]

omit [MeasurableSpace V] [BorelSpace V] in
theorem exists_intrinsic :
    ∃ K, Walk.Heat (X := Flat L) K ∧
    ∀ t, 0 < t → ∃ C : ℝ, 0 < C ∧ ∀ x y, K t x y = C * flatHeat L t x y := by
  letI := borel V
  haveI : BorelSpace V := ⟨rfl⟩
  obtain ⟨d,B,rfl⟩ := basis_of_periods L
  exact ⟨heat B,intrinsic B,fun t ht => ⟨_,scale_pos B ht,fun _ _ => rfl⟩⟩

omit [MeasurableSpace V] [BorelSpace V] in
theorem classify {K : ℝ → Flat L → Flat L → ℝ} (h : Walk.Heat K) :
    Classification K (FlatList L) := by
  haveI := compact L
  obtain ⟨F,hF,e⟩ := exists_intrinsic L
  constructor
  · intro hl t ht γ hγ hγ' a ha b hb hab
    obtain ⟨C,hC,he⟩ := e t ht
    simp only [h.unique hF ht,he]
    exact mul_lt_mul_of_pos_left (flat_sufficiency L hl ht γ hγ hγ' ha hb hab) hC
  intro hn
  apply (flat_exceptions L hn).subset
  rintro t ⟨ht,hm⟩
  obtain ⟨C,hC,he⟩ := e t ht
  refine ⟨ht,fun γ hγ a ha b hb hab => ?_⟩
  have g := hm γ hγ ha hb hab
  simp only [h.unique hF ht,he] at g
  exact le_of_mul_le_mul_left g hC
end
end PolarHeat.FlatLaw
