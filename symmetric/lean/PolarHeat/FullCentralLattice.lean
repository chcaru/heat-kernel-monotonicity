/-
Discreteness of any intermediate period group when roots span.
-/
import PolarHeat.CoweightLattice
import PolarHeat.SectorGeometry

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

namespace Alcove

variable [Fintype ι]

theorem discrete_full (h : Deck.curved R = ⊤) (hi : L ≤ coweights R) :
    DiscreteTopology L := by
  apply discreteTopology_iff_isOpen_singleton.mpr
  intro a
  let B (i : ι) := {b : L | |⟪(b:V)-a,(R i).a⟫| < 1}
  suffices ({a} : Set L) = ⋂ i, B i by
    rw [this]
    apply isOpen_iInter_of_finite
    intro i
    exact isOpen_lt (by fun_prop : Continuous fun b : L => |⟪(b:V)-a,(R i).a⟫|)
      continuous_const
  ext b
  simp only [Set.mem_singleton_iff,Set.mem_iInter,B,Set.mem_setOf_eq]
  refine ⟨by rintro rfl; simp,fun hb => ?_⟩
  have hz (v : V) (hv : v ∈ Deck.curved R) : ⟪(b:V)-a,v⟫ = 0 := by
    induction hv using Submodule.span_induction with
    | zero => simp
    | mem _ hv =>
      obtain ⟨i,rfl⟩ := hv
      obtain ⟨n,hn⟩ := hi (L.sub_mem b.property a.property) i
      rw [hn]
      have hc := hb i
      rw [hn,← Int.cast_abs] at hc
      have ht : |n| < 1 := by exact_mod_cast hc
      rw [show n = 0 by rw [abs_lt] at ht; omega,Int.cast_zero]
    | add _ _ _ _ ha hb => rw [inner_add_right,ha,hb,add_zero]
    | smul c _ _ ha => rw [real_inner_smul_right,ha,mul_zero]
  apply Subtype.ext
  exact sub_eq_zero.mp (inner_self_eq_zero.mp (hz _ (by rw [h]; exact Submodule.mem_top)))

end Alcove

end
end PolarHeat.Harmonic
