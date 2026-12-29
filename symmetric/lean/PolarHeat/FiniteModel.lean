/-
Pass to the span of the embedded manifold to obtain a full finite-dimensional orthogonal model.
-/
import PolarHeat.RealizedAction

open MeasureTheory Filter InnerProductSpace
open scoped RealInnerProductSpace Topology

namespace PolarHeat.Representation
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

open Module
open scoped InnerProductSpace

variable {T : H →L[ℝ] H} {V W : Submodule ℝ H}

variable {X : Type} [MetricSpace X] {b : X → H}

open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {z : E}

open Manifold Geometry
open scoped Manifold ContDiff
variable [ChartedSpace E X]

omit [FiniteDimensional ℝ E] in
theorem reduce [FiniteDimensional ℝ H] (h : Realized E b) :
    ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℝ G)
      (_ : FiniteDimensional ℝ G) (f : X → G), Full E f := by
  let P := Submodule.span ℝ (Set.range b)
  let f : X → P := P.orthogonalProjectionOnto ∘ b
  have hm (x : X) : (f x : H) = b x :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.subset_span (Set.mem_range_self x))
  refine ⟨P,inferInstance,inferInstance,inferInstance,f,⟨⟨?_,?_,?_,?_⟩,?_⟩⟩
  · exact fun x => (contMDiffAt_iff_contDiffAt.mpr
      P.orthogonalProjectionOnto.contDiff.contDiffAt).comp x (h.smooth x)
  · intro x y he
    exact h.inj ((hm x).symm.trans ((congrArg Subtype.val he).trans (hm y)))
  · intro x
    obtain ⟨g,hg,he⟩ := h.inverse x
    rw [← hm x] at hg
    refine ⟨g ∘ P.subtypeL,hg.comp (f := P.subtypeL) (f x)
      (contMDiffAt_iff_contDiffAt.mpr P.subtypeL.contDiff.contDiffAt),?_⟩
    filter_upwards [he] with y hy using (congrArg g (hm y)).trans hy
  · intro e
    obtain ⟨U,hU⟩ := h.equiv e
    obtain ⟨R,hR⟩ := restrict_action U (span_invariant e U hU)
    exact ⟨R,fun x => (hR (b x)).trans (congrArg _ (hU x))⟩
  rw [eq_top_iff]
  intro v _
  have hh : P ≤ (Submodule.span ℝ (Set.range f)).map P.subtype := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    exact ⟨f x,Submodule.subset_span (Set.mem_range_self x),hm x⟩
  obtain ⟨w,hw,he⟩ := hh v.property
  exact (show w = v from Subtype.ext he) ▸ hw

variable [CompleteSpace H] [IsManifold 𝓘(ℝ,E) ∞ X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X]

theorem finite_model (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hμ : ∀ e : X ≃ᵢ X, μ.map e = μ) (h : Immersion E b) (he : Equivariant b) :
    ∃ (G : Type) (_ : NormedAddCommGroup G) (_ : InnerProductSpace ℝ G)
      (_ : FiniteDimensional ℝ G) (f : X → G), Full E f := by
  obtain ⟨P,hP,hc⟩ := immersion_finite μ h
  haveI := hP.finite
  apply reduce (b := P.orthogonalProjectionOnto ∘ b)
  refine projected h.smooth hc (fun e => ?_)
  obtain ⟨U,hU⟩ := he e
  exact ⟨U,hU,hP.map U (commutes μ h.smooth.continuous e (hμ e) U hU)⟩

end
end PolarHeat.Representation
