/-
The conjugation representation with its invariant inner product.
-/
import PolarHeat.ProjectionInner
import PolarHeat.TraceIrreducible

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace
open MeasureTheory

attribute [local instance] frobenius

variable {A B : Frame}

def conjugate (g : SO) : ↥zeroTrace →ₗ[ℝ] ↥zeroTrace where
  toFun v := ⟨turn g.val v.val,turn_mem (mem_specialOrthogonalGroup_iff.mp g.property).1 v.property⟩
  map_add' v w := Subtype.ext (by
    change turn g.val (v.val + w.val) = turn g.val v.val + turn g.val w.val
    simp [turn, Matrix.mul_add,Matrix.add_mul])
  map_smul' c v := Subtype.ext (by
    change turn g.val (c • v.val) = c • turn g.val v.val
    rw [turn,turn,Matrix.mul_smul,Matrix.smul_mul])

theorem conjugate_inner (g : SO) (v w : ↥zeroTrace) :
    ⟪conjugate g v,conjugate g w⟫ = ⟪v,w⟫ := by
  change (turn g.val v.val * (turn g.val w.val)ᵀ).trace = (v.val * w.valᵀ).trace
  simp only [turn,transpose_mul,transpose_transpose,Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (g.val)ᵀ,so_mem,Matrix.one_mul,trace_mul_comm]
  simp only [Matrix.mul_assoc,so_mem,Matrix.mul_one]

theorem conjugate_irreducible (M : Submodule ℝ (↥zeroTrace))
    (hm : ∀ g, ∀ v ∈ M, conjugate g v ∈ M) : M = ⊥ ∨ M = ⊤ := by
  have ht : Closed (M.map zeroTrace.subtype) := by
    constructor
    · rintro _ ⟨v,_,rfl⟩
      exact v.property
    · rintro D hd _ ⟨v,hv,rfl⟩
      exact ⟨_,hm ⟨D,hd⟩ v hv,rfl⟩
  have h := Submodule.map_injective_of_injective zeroTrace.subtype_injective
  rcases trace_irreducible ht with b|b
  · exact Or.inl (h (b.trans (Submodule.map_bot _).symm))
  · right; apply h
    rw [b,Submodule.map_top,Submodule.range_subtype]

end
end PolarHeat.Grassmann
