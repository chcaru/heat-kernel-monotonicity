/-
A compact local-flat model bounds the lengths of all shortest representatives.
-/
import PolarHeat.FiniteSheets
import PolarHeat.MetricTransfer
import PolarHeat.PolarCover

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open MeasureTheory

variable {X A : Type} [MetricSpace X] [MetricSpace A] {L Q : Submodule ℤ V}
    {P : LocalFlats X L} {M : LocalFlats A Q} {T : Transvection P} {B : Transvection M}
    {p : A → X} {ι : Type} [Fintype ι] {W : ι → V}


open Metric Deck

variable [FiniteDimensional ℝ V] [CompactSpace A] [DiscreteTopology L]

theorem LocalFlats.transversal (M : LocalFlats A Q) (B : Transvection M) (hs : Q ≤ L) :
    ∃ (τ : Type) (_ : Fintype τ) (W : τ → V), Transversal L Q W ∧ ∃ i,W i = 0 := by
  classical
  haveI := discrete_subgroup hs
  let I := proj Q '' (L : Set V)
  let W := fun i : I => lift Q i.val
  have he (i : I) : proj Q (W i) = i.val := (short_lift _).choose_spec.1
  have hi (i : I) : InCell Q (W i) := (short_lift _).choose_spec.2
  have hw (i : I) : W i ∈ L := by
    obtain ⟨x,hx,h⟩ := i.property
    have hz := hs (proj_eq.mp (h.trans (he i).symm))
    simpa using L.add_mem hz hx
  have tr : Transversal L Q W := by
    refine ⟨hs,hw,fun z hz => ?_,fun i j e => ?_⟩
    · exact ⟨⟨proj Q z,z,hz,rfl⟩,proj_eq.mp (he _)⟩
    exact Subtype.ext (by rw [← he,← he]; exact (proj_eq.mpr e).symm)
  let D := diam (Set.univ : Set A)
  have hb (i : I) : W i ∈ closedBall (0:V) D ∩ (L : Set V) := by
    refine ⟨?_,hw i⟩
    rw [mem_closedBall,dist_zero_right,← (M.cell B.mem).mp (hi i)]
    exact dist_le_diam_of_mem isCompact_univ.isBounded (Set.mem_univ _) (Set.mem_univ _)
  let U := fun i : I => (⟨W i,hb i⟩ : ↥(closedBall (0:V) D ∩ (L : Set V)))
  haveI := (finite_period_ball L 0 D).fintype
  have hu : Function.Injective U := by
    intro i j e
    exact Subtype.ext ((he i).symm.trans ((congrArg (proj Q) (congrArg Subtype.val e)).trans (he j)))
  refine ⟨I,Fintype.ofInjective U hu,W,tr,?_⟩
  let i : I := ⟨proj Q 0,0,L.zero_mem,rfl⟩
  refine ⟨i,norm_eq_zero.mp ?_⟩
  rw [← cell_dist.mp (hi i),he]
  change ‖proj Q 0‖ = 0
  simp
end
end PolarHeat
