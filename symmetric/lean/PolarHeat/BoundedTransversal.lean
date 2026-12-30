/-
Representatives chosen by minimal length form a finite transversal when their cell is bounded.
-/
import PolarHeat.CompactTransversal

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

variable [FiniteDimensional ℝ V]  [DiscreteTopology L]

namespace Bisector

theorem finite_transversal (hs : Q ≤ L) (D : ℝ) (hD : ∀ x, InCell Q x → ‖x‖ ≤ D) :
    ∃ (τ : Type) (_ : Fintype τ) (W : τ → V), Transversal L Q W := by
  classical
  haveI := discrete_subgroup hs
  let S := proj Q '' (L : Set V)
  let W := fun i : S => lift Q i.val
  have he (i : S) : proj Q (W i) = i.val := (short_lift _).choose_spec.1
  have hi (i : S) : InCell Q (W i) := (short_lift _).choose_spec.2
  have hw (i : S) : W i ∈ L := by
    obtain ⟨x,hx,h⟩ := i.property
    have hz := hs (proj_eq.mp (h.trans (he i).symm))
    simpa using L.add_mem hz hx
  have tr : Transversal L Q W := by
    refine ⟨hs,hw,fun z hz => ?_,fun i j e => ?_⟩
    · exact ⟨⟨proj Q z,z,hz,rfl⟩,proj_eq.mp (he _)⟩
    exact Subtype.ext (by rw [← he,← he]; exact (proj_eq.mpr e).symm)

  have hb (i : S) : W i ∈ closedBall (0:V) D ∩ (L : Set V) := by
    refine ⟨?_,hw i⟩
    rw [mem_closedBall,dist_zero_right]
    exact hD _ (hi i)
  let U := fun i : S => (⟨W i,hb i⟩ : ↥(closedBall (0:V) D ∩ (L : Set V)))
  haveI := (finite_period_ball L 0 D).fintype
  have hu : Function.Injective U := by
    intro i j e
    exact Subtype.ext ((he i).symm.trans ((congrArg (proj Q) (congrArg Subtype.val e)).trans (he j)))
  exact ⟨S,Fintype.ofInjective U hu,W,tr⟩

end Bisector
end
end PolarHeat
