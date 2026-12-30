/-
Change orthonormal coordinates of a flat without changing its period types.
-/
import PolarHeat.FlatAssembly

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y : V} {r : ℝ}

variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] (A : V ≃ₗᵢ[ℝ] W)

theorem Block.transport (h : Block L) :
    Block (L.map (A.toLinearEquiv.toLinearMap.restrictScalars ℤ)) := by
  cases h with
  | line x hx =>
    rw [Submodule.map_span,Set.image_singleton]
    exact .line (A x) (by simpa using hx)
  | triangular r x y hp hx hy he =>
    rw [Submodule.map_span,Set.image_insert_eq,Set.image_singleton]
    exact .triangular r (A x) (A y) hp (by simpa) (by simpa) (by simpa)
  | checkerboard r x a b c hp hx ha hb hc xa xb xc ab ac bc =>
    simp only [Submodule.map_span,Set.image_insert_eq,Set.image_singleton]
    refine .checkerboard r (A x) (A a) (A b) (A c) hp ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      simp_all only [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.inner_map_map]

theorem FlatList.transport (h : FlatList L) :
    FlatList (L.map (A.toLinearEquiv.toLinearMap.restrictScalars ℤ)) := by
  induction h with
  | empty => rw [Submodule.map_bot];exact .empty
  | cons e b _ ih =>
    refine .cons ⟨by rw [e.eq,Submodule.map_sup],?_⟩ (b.transport A) ih
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    exact (A.inner_map_map x y).trans (e.ortho _ hx _ hy)

theorem FlatList.pull {U : Submodule ℤ W} (he : ∀ x, A x ∈ U ↔ x ∈ L)
    (h : FlatList U) : FlatList L := by
  have hq : L = U.map (A.symm.toLinearEquiv.toLinearMap.restrictScalars ℤ) := by
    ext x
    constructor
    · intro hx
      exact ⟨A x,(he x).mpr hx,A.symm_apply_apply x⟩
    rintro ⟨u,hu,rfl⟩
    exact (he (A.symm u)).mp (by rwa [A.apply_symm_apply])
  rw [hq]
  exact h.transport _

end
end PolarHeat
