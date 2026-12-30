/-
Each occurring length is attained by an active root in the same block.
-/
import PolarHeat.LengthShell
import PolarHeat.RootProjection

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

theorem active_shell (hi : touched R z i) (h : linked R i j) :
    ∃ k, linked R i k ∧ touched R z k ∧ ‖(R k).a‖ = ‖(R j).a‖ := by
  by_contra! hn
  have hz (v : V) (hv : v ∈ Submodule.span ℝ (shell R i j)) : ⟪v,z⟫ = 0 := by
    induction hv using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ a b => rw [inner_add_left,a,b,add_zero]
    | smul _ _ _ b => rw [real_inner_smul_left,b,mul_zero]
    | mem y hy =>
      obtain ⟨⟨k,rfl|rfl⟩,hb,he⟩ := hy
      · by_contra ht
        exact hn k (of_block f.nz hb) ht he
      rw [inner_neg_left,neg_eq_zero]
      rw [norm_neg] at he
      by_contra ht
      exact hn k (of_block f.nz ((block R i).neg_mem_iff.mp hb)) ht he
  exact hi (hz _ (by rw [shell_spans f h]; exact (linked.refl R i).mem))

theorem longest (ht : ∃ i, touched R z i) :
    ∃ i, touched R z i ∧ ∀ j k, touched R z k → linked R k j → ‖(R j).a‖ ≤ ‖(R i).a‖ := by
  classical
  obtain ⟨a,ha⟩ := ht
  obtain ⟨b,hb,hm⟩ := Finset.exists_max_image (univ.filter (touched R z))
    (fun j => ‖(R j).a‖) ⟨a,by simpa using ha⟩
  refine ⟨b,(mem_filter.mp hb).2,fun j k hk hkj => ?_⟩
  obtain ⟨l,_,hl,he⟩ := active_shell f hk hkj
  rw [← he]
  exact hm l (by simpa using hl)

end
end PolarHeat.Deck
