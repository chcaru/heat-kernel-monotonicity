/-
The distinct nearest sheets and equal angular lists on an open interval.
-/
import PolarHeat.SphereThreeAngles

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

namespace Fork

variable (h : Fork R L i j k) (p : Periods R L Q)
include h p

variable [FiniteDimensional ℝ V] [DiscreteTopology L]

theorem regular_lifts (hL : L = allowed R L) :
    ∀ᶠ u in 𝓝 (1/3:ℝ), ∀ c, Nearest L (forkPath R i j k u) c →
      InCell Q (forkPath R i j k u-c) ∧ Single Q (forkPath R i j k u-c) ∧
      ∃ σ : Equiv.Perm ι, ∀ l, (R l).m = (R (σ l)).m ∧
        |⟪(R l).a,forkPath R i j k u-c⟫| = |⟪(R (σ l)).a,forkPath R i j k u⟫| := by
  classical
  have hl := h.location p hL
  filter_upwards [h.near_three p hL] with u hu c hc
  have hn (w) (hw : Nearest L (forkPath R i j k u) w) :=
    (hl.points w).mpr (((h.triple p hL).points w).mpr ((hu w).mp hw))
  obtain ⟨ha,hb⟩ := single_at_nearest hc p.sub (fun w hw => hl.different c (hn c hc) w (hn w hw))
  refine ⟨ha,hb,?_⟩
  rcases (hu c).mp hc with rfl|rfl|rfl
  · exact ⟨Equiv.refl _,fun l => ⟨rfl,by simp⟩⟩
  · exact ⟨_,h.interchange p u⟩
  rw [show forkPath R i j k u = forkPath R i k j u by unfold forkPath;abel]
  exact ⟨_,h.swap.interchange p u⟩

end Fork

end
end PolarHeat.Deck
