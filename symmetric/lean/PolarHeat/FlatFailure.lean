/-
Metric form of the full flat theorem, including its fixed-segment assertion.
-/
import PolarHeat.FlatAlternative

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open Deck FlatLaw

variable {L S T : Submodule ℤ V} {W : Submodule ℝ V}


variable [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]

theorem flat_late (h : ¬FlatList L) : LastingRise (flatHeat L) := by
  obtain ⟨x,hx,hn,hr⟩ := flat_ray_rise h
  refine ⟨_,segment_lift hx,?_,?_⟩
  · simp only [zero_smul,one_smul,map_zero,dist_zero_left,cell_dist.mp hx]
    exact norm_pos_iff.mpr hn
  filter_upwards [hr] with t ht
  obtain ⟨d,hd,h₁⟩ := ht
  refine ⟨_,hd,?_⟩
  exact h₁.congr_of_eventuallyEq (Eventually.of_forall fun s =>
    descended_eq (flat_periodic _ _) (by simp))

theorem flat_failure (h : ¬FlatList L) : Failure (flatHeat L) :=
  ⟨flat_exceptions L h,flat_late h⟩

theorem flat_canonical_failure {K : ℝ → Flat L → Flat L → ℝ}
    (hk : Canonical K) (h : ¬FlatList L) : Failure K := by
  letI := borel (Flat L)
  haveI : BorelSpace (Flat L) := ⟨rfl⟩
  haveI := FlatLaw.compact L
  obtain ⟨γ,hγ,hp,he⟩ := flat_late h
  obtain ⟨F,hF,hh⟩ := FlatLaw.exists_intrinsic L
  refine ⟨(FlatLaw.classify L hk).negative h,γ,hγ,hp,?_⟩
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with t ht h₁
  obtain ⟨d,hd,hd'⟩ := ht
  obtain ⟨c,hc,hc'⟩ := hh t h₁
  refine ⟨_,mul_pos hc hd,?_⟩
  simp only [Walk.Heat.unique hk hF h₁,hc']
  exact hd'.const_mul c

/-- Every full flat torus, including dimension zero. The positive branch
is strict at all times. The negative branch has finite exceptions and
one fixed minimizing segment with eventual positive endpoint derivative. -/
theorem flat_complete (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L] :
    (∃ K, Canonical (X := Flat L) K) ∧
      ∀ K, Canonical (X := Flat L) K →
        List.TFAE [¬BddAbove (timesOf K),(timesOf K).Infinite,FlatList L,
          ∀ t, 0 < t → StrictlyDecreases (K t)] ∧ (¬FlatList L → Failure K) := by
  letI := borel (Flat L)
  haveI : BorelSpace (Flat L) := ⟨rfl⟩
  obtain ⟨F,hF,-⟩ := FlatLaw.exists_intrinsic L
  exact ⟨⟨F,hF⟩,fun K hk => ⟨(FlatLaw.classify L hk).equivalent,flat_canonical_failure hk⟩⟩
end
end PolarHeat
