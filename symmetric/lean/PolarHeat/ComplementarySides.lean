/-
An orthogonal partition of the roots induces an orthogonal decomposition of the tangent space.
-/
import PolarHeat.SideResolution

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {x y : F} {i : M.Root F}

theorem side_decompose (p : M.Partition h S) (v : T) :
    v ∈ M.side S ⊔ M.side Sᗮ := by
  induction v using M.split_induction h with
  | flat v hv =>
    have hx : (⟨v,hv⟩ : F) ∈ S ⊔ Sᗮ := by rw [sup_orthogonal_of_hasOrthogonalProjection];trivial
    obtain ⟨a,ha,b,hb,he⟩ := mem_sup.mp hx
    exact mem_sup.mpr ⟨a,(M.side_axis h).mpr ha,b,(M.side_axis h).mpr hb,
      congrArg Subtype.val he⟩
  | root j v hv =>
    rcases p j with hj|hj
    · exact mem_sup_left (M.side_root h hj hv)
    exact mem_sup_right (M.side_root h hj hv)
  | add _ _ hx hy => exact add_mem hx hy

theorem side_orthogonal (p : M.Partition h S) :
    (M.side S)ᗮ = M.side Sᗮ := by
  have hl : M.side Sᗮ ≤ (M.side S)ᗮ := by
    intro y hy x hx
    refine M.side_induction h p (P := fun x => ⟪x,y⟫ = 0) ?_ ?_ ?_ hx
    · intro v hv; exact (hy v (by rwa [orthogonal_orthogonal])).1
    · intro j hj v hv; exact M.side_perp h (i := j) hy (by rwa [orthogonal_orthogonal]) v hv
    · intro x y hx hy; rw [inner_add_left,hx,hy,add_zero]
  refine le_antisymm (fun z hz => ?_) hl
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_sup.mp (M.side_decompose h p z)
  have hd := hz a ha
  rw [inner_add_right,hl hb a ha,add_zero,inner_self_eq_zero] at hd
  rwa [hd,zero_add]

end SymmetricPair
end
end PolarHeat
