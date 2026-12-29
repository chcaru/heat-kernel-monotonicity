/-
The full signed coroot set is crystallographic, also for nonreduced restricted roots.
-/
import PolarHeat.SignedCorootsSet

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Deck

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L Q : Submodule ℤ V} {x y z : V}


namespace both

lemma root_step (h : CentralForm R L) (w : Weyl R) (i : ι) (hy : y ∈ both R) :
    ∃ k : ℤ, 2 * ⟪corootOf (R i).a,y⟫ = k * ‖corootOf (R i).a‖ ^ 2 ∧
      y - (k : ℝ) • corootOf (R i).a ∈ both R := by
  have hh : y ∈ L := h.lower (span (R := R) ▸ (Submodule.subset_span hy :
      y ∈ Submodule.span ℤ (both R)))
  obtain ⟨k,hk⟩ := h.upper i y hh
  refine ⟨k,?_,?_⟩
  · have hn := norm_ne_zero_iff.mpr (h.nonzero i)
    rw [corootOf,real_inner_smul_left,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,hk]
    field_simp
  have he : y - (k : ℝ) • corootOf (R i).a = (Mirror.mk (R i).a 0).linear y := by
    rw [Mirror.linear_eq,corootOf,←hk,smul_smul];congr 2;ring
  rw [he]
  obtain ⟨j,rfl|rfl⟩ := hy
  · exact map h w i j
  rw [map_neg]
  exact neg (map h w i j)

theorem crystal (h : CentralForm R L) (w : Weyl R) : Crystallographic (both R) := by
  refine ⟨fun _ => nz h,fun _ => neg,?_⟩
  rintro _ ⟨i,hx|hx⟩ y hy <;> rw [hx]
  · exact root_step h w i hy
  obtain ⟨k,hk,he⟩ := root_step h w i hy
  exact ⟨-k,by simp [hk],by simpa using he⟩

end both
end
end PolarHeat
