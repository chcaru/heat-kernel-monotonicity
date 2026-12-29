/-
Full rank follows from compactness. Identify two quotients by comparing distances upstairs.
-/
import PolarHeat.FlatDichotomy
import PolarHeat.EuclideanMotion

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]


variable {L : Submodule ℤ V} [DiscreteTopology L]

theorem full_of_compact [CompactSpace (Flat L)] : IsZLattice ℝ L := by
  refine ⟨Submodule.orthogonal_eq_bot_iff.mp ?_⟩
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  by_contra hn
  obtain ⟨a,-,hm⟩ := isCompact_univ.exists_isMaxOn (Set.univ_nonempty (α := Flat L))
    continuous_norm.continuousOn
  obtain ⟨r,hr⟩ := exists_gt (‖a‖/‖x‖)
  have hi : InCell L (r • x) := by
    apply cell_iff.mpr
    intro z hz
    rw [real_inner_smul_left,real_inner_comm,
      (Submodule.mem_orthogonal _ _).mp hx z (Submodule.subset_span hz),mul_zero,mul_zero]
    exact sq_nonneg _
  have hh : ‖proj L (r • x)‖ ≤ ‖a‖ := hm (Set.mem_univ _)
  rw [cell_dist.mp hi,norm_smul,Real.norm_eq_abs] at hh
  exact (not_le_of_gt ((div_lt_iff₀ (norm_pos_iff.mpr hn)).mp hr))
    ((mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans hh)

theorem compare_quotients {A X Y : Type} [MetricSpace X] [MetricSpace Y]
    {f : A → X} {g : A → Y} (hf : Function.Surjective f) (hg : Function.Surjective g)
    (he : ∀ a b, dist (f a) (f b) = dist (g a) (g b)) : Nonempty (X ≃ᵢ Y) := by
  let F := g ∘ Function.surjInv hf
  have hF : Isometry F := by
    rw [isometry_iff_dist_eq]
    intro x y
    simp only [F,Function.comp_apply,← he,Function.surjInv_eq]
  have h : Function.Surjective F := by
    intro y
    obtain ⟨a,rfl⟩ := hg y
    exact ⟨f a, dist_eq_zero.mp (by simp [F,← he,Function.surjInv_eq])⟩
  exact ⟨⟨Equiv.ofBijective _ ⟨hF.injective,h⟩,hF⟩⟩


theorem flat_distance (L : Submodule ℤ V) [DiscreteTopology L] (a b : V) :
    IsLeast ((fun z => dist a (b+z)^2) '' (L : Set V))
      (dist (proj L a) (proj L b)^2) := by
  rw [dist_eq_norm,← map_sub]
  constructor
  · obtain ⟨v,hv,hi⟩ := short_lift (proj L (a-b))
    refine ⟨a-b-v,proj_eq.mp hv,?_⟩
    dsimp only
    rw [dist_eq_norm,show a - (b+(a-b-v)) = v by abel,← hv,cell_dist.mp hi]
  rintro _ ⟨z,hz,rfl⟩
  have he : proj L (a-b) = proj L (a-b-z) :=
    (proj_eq.mpr (show a-b-(a-b-z) ∈ L by simpa using hz)).symm
  dsimp only
  rw [he,dist_eq_norm,← sub_sub]
  exact pow_le_pow_left₀ (norm_nonneg _) (proj_short ..) _
end
end PolarHeat
