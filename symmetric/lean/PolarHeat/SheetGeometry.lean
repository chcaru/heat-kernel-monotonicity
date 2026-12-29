/-
All nearest sheets on the subgroup side have the same positive
first variation. The other side is regular; the zero sheet has
at least two nearest coroot representatives.
-/
import PolarHeat.SheetDistance

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L H : Submodule ℤ V} {z w ξ : V}

def Single (Q : Submodule ℤ V) (x : V) := ∃! a, Nearest Q x a

variable {Q : Submodule ℤ V}

namespace Cutting

variable (h : Cutting L H z ξ)
include h

lemma inside_derivative [FiniteDimensional ℝ V] [DiscreteTopology Q]
    (hq : Q ≤ H) (hw : w ∈ H)
    (he : cost Q w (cutPoint z ξ) = ‖cutPoint z ξ‖ ^ 2 / 2) :
    HasDerivAt (fun t : ℝ => cost Q w (cutPoint z ξ + t • (z-ξ)))
      (ratio z ξ * ‖z-ξ‖ ^ 2) 0 := by
  apply cost_derivative
  intro a ha
  exact h.equal_slope (sheet_near (hq.trans h.sub) (h.sub hw) h.minimizing he ha)
    (H.add_mem hw (hq ha.1))

lemma outside_single [FiniteDimensional ℝ V] [DiscreteTopology Q]
    (hq : Q ≤ H) (hw : w ∈ L) (hn : w ∉ H)
    (he : cost Q w (cutPoint z ξ) = ‖cutPoint z ξ‖ ^ 2 / 2) :
    Single Q (cutPoint z ξ - w) := by
  have ha (a : V) (ha : Nearest Q (cutPoint z ξ - w) a) : w + a = z :=
    h.unique_outside (sheet_near (hq.trans h.sub) hw h.minimizing he ha)
      (fun e => hn (by simpa using H.sub_mem e (hq ha.1)))
  obtain ⟨a,hm⟩ := exists_nearest Q (cutPoint z ξ - w)
  exact ⟨a,hm,fun b hb => add_left_cancel ((ha b hb).trans (ha a hm).symm)⟩

lemma zero_multiple (hq : Q ≤ H) (hq' : (2 : ℝ) • ξ ∈ Q) (hn : ξ ≠ 0) :
    ¬Single Q (cutPoint z ξ - 0) := by
  rw [sub_zero]
  have hm := hq.trans h.sub
  have he := h.minimizing
  have h0 : Nearest Q (cutPoint z ξ) 0 := ⟨Q.zero_mem, fun _ k => he.2 _ (hm k)⟩
  have h1 : Nearest Q (cutPoint z ξ) ((2 : ℝ) • ξ) :=
    ⟨hq',fun _ k => h.near_twice.2 _ (hm k)⟩
  exact fun e => smul_ne_zero two_ne_zero hn (e.unique h1 h0)

lemma positive : 0 < ratio z ξ * ‖z-ξ‖ ^ 2 := mul_pos h.range.1 h.pos_diff

end Cutting
end
end PolarHeat
