/-
Each restricted root of an orthogonally split tangent space belongs to a single summand.
-/
import PolarHeat.SummandFlat
import PolarHeat.RootFrame

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Submodule

variable {M} {D : Submodule ℝ T} (s : M.Summand D) [FiniteDimensional ℝ T]
include s

variable {F : Submodule ℝ T} (h : M.Flat F)

open Deck

theorem Summand.root_side (i : M.Root F) :
    (M.weight h i : T) ∈ D ∨ (M.weight h i : T) ∈ Dᗮ := by
  obtain ⟨v,hv,w,hw,he⟩ := Submodule.mem_sup.mp
    (show (M.weight h i : T) ∈ D ⊔ Dᗮ by rw [sup_orthogonal_of_hasOrthogonalProjection];trivial)
  have hf : v+w ∈ F := by rw [he];exact (M.weight h i).2
  let a : F := ⟨v,s.flat_part h hv hw hf⟩
  let b : F := ⟨w,by simpa [a] using F.sub_mem hf a.2⟩
  obtain ⟨z,hz,hn⟩ := M.witness i
  have ht : (⟪M.weight h i,a⟫*⟪M.weight h i,b⟫) • z = 0 :=
    (M.root_eq h i hz a b).symm.trans (s.cross_jac hv hw z)
  have hy : ⟪v,w⟫ = 0 := hw v hv
  rw [← he]
  rcases mul_eq_zero.mp ((smul_eq_zero.mp ht).resolve_right hn) with e|e
  · change ⟪(M.weight h i:T),v⟫ = 0 at e
    rw [← he,inner_add_left,real_inner_comm v w,hy,add_zero,inner_self_eq_zero] at e
    right; rwa [e,zero_add]
  change ⟪(M.weight h i:T),w⟫ = 0 at e
  rw [← he,inner_add_left,hy,zero_add,inner_self_eq_zero] at e
  left; rwa [e,add_zero]

theorem Summand.normal_side (i : M.Root F) :
    ((M.roots h i).a : T) ∈ D ∨ ((M.roots h i).a : T) ∈ Dᗮ := by
  rcases s.root_side h i with ha|hb
  · exact Or.inl (D.smul_mem (Real.pi⁻¹) ha)
  exact Or.inr (Dᗮ.smul_mem (Real.pi⁻¹) hb)

end SymmetricPair
end
end PolarHeat
