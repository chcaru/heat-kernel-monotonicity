/-
An invariant subspace gives an orthogonal action that commutes with projection.
-/
import PolarHeat.FiniteRecovery

open MeasureTheory Filter InnerProductSpace
open scoped RealInnerProductSpace Topology

namespace PolarHeat.Representation
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]

open Module
open scoped InnerProductSpace

variable {T : H →L[ℝ] H} {V W : Submodule ℝ H}

omit [CompleteSpace H] in
lemma Stable.map (h : Stable T V) (U : H ≃ₗᵢ[ℝ] H) (hu : ∀ v, T (U v) = U (T v)) :
    V.map U.toLinearEquiv.toLinearMap = V := by
  ext v
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact h.invariant U hu a ha
  have hs (w : H) : T (U.symm w) = U.symm (T w) := by
    apply U.injective
    rw [← hu,U.apply_symm_apply,U.apply_symm_apply]
  exact fun hv => ⟨_,h.invariant U.symm hs v hv,U.apply_symm_apply v⟩

omit [CompleteSpace H] in
theorem restrict_action [V.HasOrthogonalProjection] (U : H ≃ₗᵢ[ℝ] H)
    (hu : V.map U.toLinearEquiv.toLinearMap = V) :
    ∃ R : V ≃ₗᵢ[ℝ] V, ∀ v, R (V.orthogonalProjectionOnto v) =
      V.orthogonalProjectionOnto (U v) := by
  let R := (U.submoduleMap V).trans (LinearIsometryEquiv.ofEq _ _ hu)
  refine ⟨R,fun v => Subtype.ext ?_⟩
  have ht := Submodule.starProjection_map_apply U V (U v)
  rw [U.symm_apply_apply] at ht
  have hi (V W : Submodule ℝ H) [V.HasOrthogonalProjection] [W.HasOrthogonalProjection]
      (he : V = W) (x : H) : V.starProjection x = W.starProjection x := by subst W; rfl
  exact ht.symm.trans (hi _ _ hu _)

omit [CompleteSpace H] in
lemma span_invariant {X : Type} [MetricSpace X] {b : X → H} (e : X ≃ᵢ X)
    (U : H ≃ₗᵢ[ℝ] H) (hu : ∀ x, U (b x) = b (e x)) :
    (Submodule.span ℝ (Set.range b)).map U.toLinearEquiv.toLinearMap =
      Submodule.span ℝ (Set.range b) := by
  rw [Submodule.map_span]
  congr 1
  ext w
  constructor
  · rintro ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨_,(hu x).symm⟩
  rintro ⟨x,rfl⟩
  exact ⟨b (e.symm x),⟨_,rfl⟩,(hu _).trans (congrArg b (e.apply_symm_apply _))⟩

end
end PolarHeat.Representation
