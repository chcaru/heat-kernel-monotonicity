/-
The same minimum-norm list works everywhere on the closed coroot cell.
-/
import PolarHeat.NearestDescent
import PolarHeat.WeylCoroots

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L H Q : Submodule ℤ V} {z ξ : V}

variable {x y w : V}
open PDE Deck

variable {ι : Type} [Fintype ι] {R : ι → Factor V}

omit [Fintype ι] in
lemma both.pairing (p : CentralForm R L) (hz : z ∈ L) (hw : w ∈ both R) :
    ∃ n : ℤ, 2 * ⟪z,w⟫ = n * ‖w‖ ^ 2 := by
  have aux (i : ι) : ∃ n : ℤ, 2 * ⟪z,corootOf (R i).a⟫ = n * ‖corootOf (R i).a‖ ^ 2 := by
    obtain ⟨k,hk⟩ := p.upper i z hz
    refine ⟨k,?_⟩
    have hn := norm_ne_zero_iff.mpr (p.nonzero i)
    rw [corootOf,real_inner_smul_right,real_inner_comm,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hk]
    field_simp
  obtain ⟨i,rfl|rfl⟩ := hw
  · exact aux i
  obtain ⟨k,hk⟩ := aux i
  exact ⟨-k,by simp [hk]⟩

variable [FiniteDimensional ℝ V] [DiscreteTopology ↥(corootSpan R)]

theorem central_nearest (p : CentralForm R L) (hw : Weyl R)
    (hz : z ∈ L) (hx : InCell (corootSpan R) x) :
    ∃ y, Nearest (corootSpan R) (x-z) y ∧ InCell (corootSpan R) (z+y) := by
  obtain ⟨y,hy,hm⟩ := minimum_nearest (corootSpan R) x z
  refine ⟨y,hy,?_⟩
  rw [← both.span,(both.crystal p hw).cell]
  intro w he
  exact nearest_descent hx hy hm (by rw [← both.span]; exact Submodule.subset_span he)
    (both.pairing p (L.add_mem hz (p.lower hy.1)) he)
end
end PolarHeat
