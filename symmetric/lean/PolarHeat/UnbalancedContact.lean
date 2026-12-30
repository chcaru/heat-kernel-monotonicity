/-
An unbalanced first shell picks one fixed, eventually rising incoming direction at that very contact.
-/
import PolarHeat.TorusVanishing

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {t s r : ℝ} {x y q v w z : V}

variable {K : ℝ → Flat L → Flat L → ℝ} (k : Canonical K)

include k
theorem Canonical.unbalanced (c : Contact L q) {B : Finset V}
    (hB : ∀ z,z ∈ B ↔ Nearest L q z) (hu : ∑ z ∈ B,(q-z) ≠ 0) :
    ∃ z,Nearest L q z ∧ ∀ᶠ t in atTop, 0 < FlatLaw.slope K q (q-z) t := by
  have hn : B.Nonempty := by
    by_contra he
    apply hu
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty]
  obtain ⟨y,hy⟩ := hn
  have hm := (hB _).mp hy
  have hd (z : V) : z ∈ B ↔ z ∈ L ∧ ‖q-z‖^2 = ‖q-y‖^2 := by
    rw [hB]
    constructor
    · exact fun hz => ⟨hz.1,by rw [hz.eq_dist hm]⟩
    rintro ⟨hz,he⟩
    exact ⟨hz,fun w hw => ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he).trans_le (hm.2 w hw)⟩
  by_contra h
  apply hu
  rw [← inner_self_eq_zero (𝕜 := ℝ),inner_sum]
  refine sum_eq_zero fun z hz => ?_
  rw [← distanceSeries_mass L q (q-z) _ _ hd]
  exact k.no_incoming c h ((hB _).mp hz) _
end
end PolarHeat
