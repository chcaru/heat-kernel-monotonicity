/-
Within a root component every nonempty shell of constant root length spans the component.
-/
import PolarHeat.CrystallographicRoots
import PolarHeat.IsolatedRoots
import PolarHeat.AlcoveFolding

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

variable {ξ w : V}

open Harmonic Dynkin
variable [Fintype ι] (f : Arrangement R)
include f

def shell (R : ι → Factor V) (i j : ι) : Set V :=
  {v | v ∈ roots R ∧ v ∈ block R i ∧ ‖v‖ = ‖(R j).a‖}

theorem shell_invariant (h : linked R i k) (hx : x ∈ Submodule.span ℝ (shell R i j)) :
    reflect (R k).a x ∈ Submodule.span ℝ (shell R i j) := by
  induction hx using Submodule.span_induction with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ a b => rw [map_add]; exact Submodule.add_mem _ a b
  | smul _ _ _ b => rw [map_smul]; exact Submodule.smul_mem _ _ b
  | mem y hy =>
    obtain ⟨hr,hb,he⟩ := hy
    refine Submodule.subset_span ⟨f.closed ⟨k,Or.inl rfl⟩ hr,?_,by rw [LinearIsometryEquiv.norm_map,he]⟩
    rw [Alcove.reflected,corootOf]
    exact (block R i).sub_mem hb ((block R i).smul_mem _ ((block R i).smul_mem _ h.mem))

theorem shell_spans (h : linked R i j) : Submodule.span ℝ (shell R i j) = block R i := by
  let S := Submodule.span ℝ (shell R i j)
  let B := fun a => linked R i a ∧ (R a).a ∈ S
  have step (a b : ι) (hn : ⟪(R a).a,(R b).a⟫ ≠ 0) (ha : B a) : B b := by
    have hb := ha.1.join (Relation.EqvGen.rel a b hn)
    refine ⟨hb,?_⟩
    have hd := S.sub_mem ha.2 (shell_invariant f hb ha.2)
    rw [Alcove.reflected,sub_sub_cancel,corootOf] at hd
    have hp := norm_pos_iff.mpr (f.nz b)
    exact (S.smul_mem_iff (by positivity : (2 / ‖(R b).a‖ ^ 2) ≠ 0)).mp
      ((S.smul_mem_iff hn).mp hd)
  have prop (a b : ι) (hh : linked R a b) : B a ↔ B b := by
    induction hh with
    | rel a b r => exact ⟨step a b r,step b a (by rwa [real_inner_comm])⟩
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ij => exact ih.trans ij
  refine le_antisymm (Submodule.span_le.mpr fun _ hv => hv.2.1) (Submodule.span_le.mpr ?_)
  rintro _ ⟨k,hk,rfl⟩
  have hj : B j := ⟨h,Submodule.subset_span ⟨⟨j,Or.inl rfl⟩,h.mem,rfl⟩⟩
  exact ((prop j k (h.rev.join hk)).mp hj).2

end
end PolarHeat.Deck
