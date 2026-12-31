/-
The two adjacent parity extensions both have relative index two.
-/
import PolarHeat.SignedDuality

open MeasureTheory Finset Module
open scoped RealInnerProductSpace

namespace PolarHeat.ClassicalType
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} {f : Fin (n+1) → V} {r : ℝ} {x y : V}
    {L M : Submodule ℤ V}

open PDE

omit [InnerProductSpace ℝ V] in
lemma index_two (h : M = L ⊔ Submodule.span ℤ {x}) (hx : x ∉ L) (ht : (2:ℤ) • x ∈ L) :
    L.toAddSubgroup.relIndex M.toAddSubgroup = 2 := by
  rw [h]
  refine AddSubgroup.relIndex_eq_two_iff_exists_notMem_and.mpr
    ⟨x,show x ∈ L ⊔ Submodule.span ℤ {x} from Submodule.mem_sup.mpr ⟨0,L.zero_mem,x,Submodule.subset_span rfl,zero_add _⟩,hx,?_⟩
  intro y hy
  rcases parity ht hy with a|a
  · exact .inr a
  left
  change y + x ∈ L
  rw [two_smul] at ht
  simpa only [← add_assoc,sub_add_cancel] using L.add_mem a ht

theorem Chart.even_index (h : Chart r f) :
    (even f).toAddSubgroup.relIndex (cube f).toAddSubgroup = 2 :=
  index_two (cube_eq f 0) (h.unit_out _) (double_mem f _)

theorem Chart.half_index (h : Chart r f) :
    (cube f).toAddSubgroup.relIndex (half f).toAddSubgroup = 2 := by
  apply index_two rfl h.halfSum_out
  rw [halfSum,two_smul,← add_smul,show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul]
  exact (cube f).sum_mem fun i _ => unit_mem f i

end
end PolarHeat.ClassicalType
