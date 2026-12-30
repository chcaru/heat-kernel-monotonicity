/-
Smoothness can be tested in the embedding and on the images of the points of the manifold.
-/
import PolarHeat.IsometryMatrices

open Filter Manifold
open scoped RealInnerProductSpace Topology Manifold ContDiff

namespace PolarHeat.Representation.Full
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Type} [MetricSpace X] {b : X → H}
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (h : Full E b)

open Module

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Y : Type} [TopologicalSpace Y] [ChartedSpace F Y]

include h in
theorem recover [CompactSpace X] {f : Y → X}
    (hf : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,H) ∞ (b ∘ f)) : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ f := by
  have hc : Continuous f :=
    (h.smooth.continuous.isClosedEmbedding h.inj).isEmbedding.continuous_iff.mpr hf.continuous
  intro y
  obtain ⟨g,hg,hU⟩ := h.inverse (f y)
  apply (hg.comp y (hf y)).congr_of_eventuallyEq
  filter_upwards [(hc.tendsto _).eventually hU] with z hz using hz.symm

theorem matrix_smooth [FiniteDimensional ℝ H] {T : Y → H →L[ℝ] H}
    (ht : ∀ v, ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,H) ∞ (fun y => T y v)) :
    ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,H →L[ℝ] H) ∞ T := by
  let B := finBasis ℝ H
  let U : (Fin (finrank ℝ H) → H) ≃ₗ[ℝ] (H →L[ℝ] H) :=
    (B.constr ℝ).trans LinearMap.toContinuousLinearMap
  have hu : ContMDiff 𝓘(ℝ,Fin (finrank ℝ H) → H) 𝓘(ℝ,H →L[ℝ] H) ∞ U :=
    contMDiff_iff_contDiff.mpr U.toContinuousLinearEquiv.contDiff
  have hd : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,Fin (finrank ℝ H) → H) ∞
      (fun y i => T y (B i)) := contMDiff_pi_space.mpr fun i => ht (B i)
  have he : T = U ∘ (fun y i => T y (B i)) := by
    funext y
    apply ContinuousLinearMap.coe_injective
    apply B.ext
    intro i
    exact (B.constr_basis ℝ (fun j => T y (B j)) i).symm
  rw [he]
  exact hu.comp hd

theorem rep_smooth [FiniteDimensional ℝ H] {e : Y → X ≃ᵢ X}
    (he : ∀ x, ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,E) ∞ (fun y => e y x)) :
    ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,H →L[ℝ] H) ∞ (fun y => h.rep (e y)) := by
  apply matrix_smooth
  intro v
  have hv : v ∈ Submodule.span ℝ (Set.range b) := by rw [h.spans]; trivial
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨x,rfl⟩ := hv
    simp only [h.apply]
    exact h.smooth.comp (he x)
  | zero => simp only [map_zero]; exact contMDiff_const
  | add x y _ _ hx hy =>
    simp only [map_add]
    exact hx.add hy
  | smul r x _ hx =>
    simp only [map_smul]
    exact (contMDiff_const : ContMDiff 𝓘(ℝ,F) 𝓘(ℝ,ℝ) ∞ (fun _ : Y => r)).smul hx

end
end PolarHeat.Representation.Full
