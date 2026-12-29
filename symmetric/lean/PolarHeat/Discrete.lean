/-
A discrete period group has only finitely many representatives
in any ball. Minima are attained on arbitrary nonempty subsets.
-/
import PolarHeat.Nearest
import Mathlib.Algebra.Module.ZLattice.Basic

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {L : Submodule ℤ V}

omit [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] in
lemma discrete_subperiod [DiscreteTopology L] {S : Submodule ℤ V} (h : S ≤ L) :
    DiscreteTopology S :=
  (isDiscrete_iff_discreteTopology (s := (S : Set V))).mp
    (((isDiscrete_iff_discreteTopology (s := (L : Set V))).mpr inferInstance).mono h)

variable [DiscreteTopology L]

lemma finite_period_ball (L : Submodule ℤ V) [DiscreteTopology L] (q : V) (r : ℝ) :
    (Metric.closedBall q r ∩ (L : Set V)).Finite := by
  change ((_ : Set V) ∩ L.toAddSubgroup).Finite
  have : DiscreteTopology L.toAddSubgroup := (inferInstance : DiscreteTopology L)
  exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete
    Metric.isBounded_closedBall inferInstance

lemma min_period (q : V) {P : V → Prop} (h : ∃ x ∈ L, P x) :
    ∃ x ∈ L, P x ∧ ∀ y ∈ L, P y → ‖q - x‖ ≤ ‖q - y‖ := by
  classical
  obtain ⟨x, hx, px⟩ := h
  have hf := (finite_period_ball L q ‖q - x‖).inter_of_left {y | P y}
  have hmem (y : V) : y ∈ hf.toFinset ↔ (‖q - y‖ ≤ ‖q - x‖ ∧ y ∈ L) ∧ P y := by
    simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Metric.mem_closedBall,
      dist_eq_norm', SetLike.mem_coe, Set.mem_setOf_eq]
  obtain ⟨u, hu, ht⟩ := hf.toFinset.exists_min_image (fun t => ‖q - t‖)
    ⟨x, (hmem x).mpr ⟨⟨le_rfl, hx⟩, px⟩⟩
  obtain ⟨⟨hux, hu⟩, pu⟩ := (hmem u).mp hu
  refine ⟨u, hu, pu, fun y hy py => ?_⟩
  rcases le_total ‖q - y‖ ‖q - x‖ with h | h
  · exact ht _ ((hmem y).mpr ⟨⟨h, hy⟩, py⟩)
  · exact hux.trans h

lemma exists_nearest (L : Submodule ℤ V) [DiscreteTopology L] (q : V) :
    ∃ z, Nearest L q z := by
  obtain ⟨z, hz, -, hm⟩ := min_period q (P := fun _ => True) ⟨0, L.zero_mem, trivial⟩
  exact ⟨z, hz, fun y hy => hm y hy trivial⟩

lemma shortest_complement {S : Submodule ℤ V} (h : ¬ L ≤ S) :
    ∃ w ∈ L, w ∉ S ∧ ∀ z ∈ L, z ∉ S → ‖w‖ ^ 2 ≤ ‖z‖ ^ 2 := by
  have he : ∃ x ∈ L, x ∉ S := Set.not_subset.mp h
  obtain ⟨w, hw, hws, hm⟩ := min_period (0 : V) (P := fun x => x ∉ S) he
  refine ⟨w, hw, hws, fun z hz hzs => ?_⟩
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (by simpa using hm z hz hzs)
end
end PolarHeat
