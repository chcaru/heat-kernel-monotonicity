/-
Compactness of the pair space reduces smooth recovery and separation to one finite invariant subspace.
-/
import PolarHeat.LocalRecovery

open MeasureTheory Filter InnerProductSpace
open scoped RealInnerProductSpace Topology

namespace PolarHeat.Representation
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]

open Module
open scoped InnerProductSpace

variable {T : H →L[ℝ] H} {V W : Submodule ℝ H}

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ] {b : X → H}

open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {z : E}

open Manifold Geometry
open scoped Manifold ContDiff
variable [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

/-- A smooth injective Hilbert space immersion. The differential is read in a source chart. -/
structure Immersion (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E X] (b : X → H) : Prop where
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ b
  separates : Function.Injective b
  injective : ∀ x, Function.Injective (fderiv ℝ (b ∘ (chartAt E x).symm) (chartAt E x x))

theorem immersion_finite (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (h : Immersion E b) : ∃ V, Stable (moment μ b) V ∧ ∀ p : X × X, Captures E b V p := by
  have hc := h.smooth.continuous
  have hl (p : X × X) : ∃ V, Stable (moment μ b) V ∧ ∀ᶠ q in 𝓝 p, Captures E b V q := by
    obtain ⟨x,y⟩ := p
    by_cases he : x = y
    · subst y
      exact local_capture μ x h.smooth (h.injective x)
    obtain ⟨V,hV,hv⟩ := separates_pair μ hc h.separates he
    refine ⟨V,hV,?_⟩
    have ho := V.isClosed_orthogonal.isOpen_compl.preimage
      ((hc.comp continuous_fst).sub (hc.comp continuous_snd))
    filter_upwards [ho.mem_nhds hv] with q hq using fun ht => (hq ht).elim
  suffices (∃ V, Stable (moment μ b) V ∧ ∀ p ∈ Set.univ, Captures E b V p) by
    simpa using this
  apply isCompact_univ.induction_on
    (p := fun U => ∃ V, Stable (moment μ b) V ∧ ∀ p ∈ U, Captures E b V p)
  · exact ⟨⊥,stable_zero _,by simp⟩
  · rintro S U h ⟨V,hV,hU⟩
    exact ⟨V,hV,fun y hy => hU _ (h hy)⟩
  · rintro S U ⟨V,hV,hS⟩ ⟨W,hW,hU⟩
    refine ⟨V ⊔ W,hV.sup hW,?_⟩
    rintro p (h|h)
    · exact (hS _ h).mono le_sup_left
    exact (hU _ h).mono le_sup_right
  intro p _
  obtain ⟨V,hV,h⟩ := hl p
  exact ⟨_,mem_nhdsWithin_of_mem_nhds h,V,hV,fun _ h => h⟩

end
end PolarHeat.Representation
