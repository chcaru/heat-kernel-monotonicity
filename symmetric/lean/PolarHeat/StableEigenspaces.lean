/-
Finite invariant subspaces from the nonzero eigenspaces of a compact symmetric operator.
-/
import PolarHeat.MomentKernel

open MeasureTheory Filter InnerProductSpace
open scoped RealInnerProductSpace Topology

namespace PolarHeat.Representation
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]

open Module
open scoped InnerProductSpace

variable {T : H →L[ℝ] H} {V W : Submodule ℝ H}

/-- A finite-dimensional subspace preserved by every orthogonal symmetry of T. -/
structure Stable (T : H →L[ℝ] H) (V : Submodule ℝ H) : Prop where
  finite : FiniteDimensional ℝ V
  invariant : ∀ U : H ≃ₗᵢ[ℝ] H, (∀ v, T (U v) = U (T v)) → ∀ v ∈ V, U v ∈ V

omit [CompleteSpace H] in
lemma stable_zero (T : H →L[ℝ] H) : Stable T ⊥ := by
  exact ⟨inferInstance,by simp⟩

omit [CompleteSpace H] in
lemma Stable.sup (h : Stable T V) (k : Stable T W) : Stable T (V ⊔ W) := by
  haveI := h.finite
  haveI := k.finite
  refine ⟨inferInstance,fun U hu v hv => ?_⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Submodule.mem_sup.mp hv
  exact Submodule.mem_sup.mpr ⟨_,h.invariant U hu _ ha,_,k.invariant U hu _ hb,(map_add U a b).symm⟩

lemma stable_level (h : IsCompactOperator T) (t : ℝ) (ht : t ≠ 0) :
    Stable T (Module.End.eigenspace T.toLinearMap t) := by
  refine ⟨ContinuousLinearMap.finite_dimensional_eigenspace h t ht,fun U hu v hv => ?_⟩
  rw [Module.End.mem_eigenspace_iff] at hv ⊢
  change T v = _ at hv
  change T (U v) = _
  rw [hu,hv,map_smul]

theorem stable_null (h : IsCompactOperator T) (hs : T.toLinearMap.IsSymmetric)
    {v : H} (hv : ∀ V, Stable T V → v ∈ Vᗮ) : T v = 0 := by
  let d := fun t : ℝ => Module.End.eigenspace T.toLinearMap t
  have hl : (⨆ t, d t) ≤ (ℝ ∙ T v)ᗮ := by
    apply iSup_le
    intro t w hw
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left]
    have he : T w = t • w := Module.End.mem_eigenspace_iff.mp hw
    change ⟪w,T.toLinearMap v⟫ = 0
    rw [← hs w v,show T.toLinearMap w = t • w from he,real_inner_smul_left]
    by_cases ht : t = 0
    · rw [ht,zero_mul]
    rw [(Submodule.mem_orthogonal _ _ |>.mp (hv _ (stable_level h t ht))) w hw,mul_zero]
  have hm : T v ∈ (⨆ t, d t)ᗮ := fun w hw =>
    Submodule.mem_orthogonal_singleton_iff_inner_left.mp (hl hw)
  rw [ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot h hs] at hm
  exact hm

end
end PolarHeat.Representation
