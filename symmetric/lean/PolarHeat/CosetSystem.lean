/-
Identification of lifts by cosets, including the exact two active sheets at a shortest midpoint.
-/
import PolarHeat.Obstruction
import PolarHeat.Midpoint

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L H : Submodule ℤ V} {z w ξ : V}

variable {ι : Type} {W : ι → V} {Q : Submodule ℤ V} {i j : ι} {c x : V}

structure Transversal (L Q : Submodule ℤ V) (W : ι → V) : Prop where
  sub : Q ≤ L
  periods : ∀ i, W i ∈ L
  complete : ∀ z ∈ L, ∃ i, z - W i ∈ Q
  unique : ∀ i j, W i - W j ∈ Q → i = j

namespace Transversal

variable (p : Transversal L Q W)
include p

omit [InnerProductSpace ℝ V] in
lemma only (hi : c - W i ∈ Q) (hj : c - W j ∈ Q) : i = j :=
  p.unique i j (by simpa using Q.sub_mem hj hi)

lemma far_mid [FiniteDimensional ℝ V] [DiscreteTopology Q]
    (h : Outside L H z) (hi : 0 - W i ∈ Q) (hj : z - W j ∈ Q)
    {k : ι} (hki : k ≠ i) (hkj : k ≠ j) :
    ‖mid z‖ ^ 2 / 2 < cost Q (W k) (mid z) := by
  have hx : InCell L (mid z) := (h.midpoint _).mpr (Or.inl rfl)
  refine lt_of_le_of_ne (cost_lower p.sub (p.periods k) hx) ?_
  intro he
  obtain ⟨v,hv⟩ := exists_nearest Q (mid z - W k)
  rcases (h.midpoint _).mp (sheet_near p.sub (p.periods k) hx he.symm hv) with e|e
  · exact hki (p.only (by rw [← e,add_sub_cancel_left]; exact hv.1) hi)
  exact hkj (p.only (by rw [← e,add_sub_cancel_left]; exact hv.1) hj)

end Transversal

omit [InnerProductSpace ℝ V] in
lemma single_at_nearest (hc : Nearest L x c) (hq : Q ≤ L)
    (hu : ∀ y, Nearest L x y → y-c ∈ Q → y = c) :
    InCell Q (x-c) ∧ Single Q (x-c) := by
  have h0 : InCell Q (x-c) := ⟨Q.zero_mem,fun y hy => hc.translate.2 _ (hq hy)⟩
  refine ⟨h0,0,h0,?_⟩
  intro y hy
  have hh : Nearest L x (c+y) :=
    ⟨L.add_mem hc.1 (hq hy.1), fun w hw => by
      rw [← sub_sub]
      exact (hy.2 _ Q.zero_mem).trans (by rw [sub_zero]; exact hc.2 _ hw)⟩
  exact add_eq_left.mp (hu (c+y) hh (by simpa using hy.1))

lemma Outside.unique_sheet (h : Outside L H z) (hq : Q ≤ H)
    (hc : Nearest L (mid z) c) :
    InCell Q (mid z-c) ∧ Single Q (mid z-c) := by
  refine single_at_nearest hc (hq.trans h.sub) ?_
  intro y hy he
  rcases (h.midpoint _).mp hc with rfl|rfl <;>
    rcases (h.midpoint _).mp hy with rfl|rfl
  · rfl
  · exact (h.away (by simpa using hq he)).elim
  · exact (h.away (by simpa using H.neg_mem (hq he))).elim
  rfl
end
end PolarHeat
