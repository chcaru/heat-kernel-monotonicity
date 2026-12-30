/-
Transfer the exterior action to the Euclidean space on triples.
-/
import PolarHeat.GrassmannSO
import PolarHeat.ExteriorIrreducible
import Mathlib.Analysis.InnerProductSpace.PiL2

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

open scoped Matrix.Norms.Frobenius RealInnerProductSpace

attribute [local instance] frobenius

abbrev W := EuclideanSpace ℝ J

def move (g : SO) : W →ₗ[ℝ] W where
  toFun v := WithLp.toLp 2 (exterior 3 g.val *ᵥ v.ofLp)
  map_add' v w := by
    apply WithLp.ofLp_injective
    exact Matrix.mulVec_add (exterior 3 g.val) v.ofLp w.ofLp
  map_smul' c v := by
    apply WithLp.ofLp_injective
    exact Matrix.mulVec_smul (exterior 3 g.val) c v.ofLp

theorem move_inner (g : SO) (v w : W) : ⟪move g v,move g w⟫ = ⟪v,w⟫ := by
  have he := (mem_orthogonalGroup_iff' _ _).mp
    (exterior_orthogonal (k := 3) (mem_specialOrthogonalGroup_iff.mp g.property).1)
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,move,LinearMap.coe_mk,
    AddHom.coe_mk]
  rw [dotProduct_mulVec,← mulVec_transpose,mulVec_mulVec,he,one_mulVec]

theorem move_irreducible (M : Submodule ℝ W)
    (hm : ∀ g, ∀ v ∈ M, move g v ∈ M) : M = ⊥ ∨ M = ⊤ := by
  let e := WithLp.linearEquiv 2 ℝ (J → ℝ)
  have ht : Stable (M.map e.toLinearMap) := by
    rintro D hd _ ⟨v,hv,rfl⟩
    exact ⟨_,hm ⟨D,hd⟩ v hv,rfl⟩
  have h := Submodule.map_injective_of_injective (f := e.toLinearMap) e.injective
  rcases wedge_irreducible ht with b|b
  · exact Or.inl (h (b.trans (Submodule.map_bot _).symm))
  · right; apply h
    rw [b,Submodule.map_top,e.range]

end
end PolarHeat.Grassmann
