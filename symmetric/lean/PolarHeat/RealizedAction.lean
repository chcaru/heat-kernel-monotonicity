/-
The projected representation is a smooth embedding with orthogonal lifts for all metric isometries.
-/
import PolarHeat.InvariantProjection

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

def Equivariant (b : X → H) : Prop :=
  ∀ e : X ≃ᵢ X, ∃ U : H ≃ₗᵢ[ℝ] H, ∀ x, U (b x) = b (e x)

structure Realized (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (b : X → H) : Prop where
  smooth : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ b
  inj : Function.Injective b
  inverse : ∀ x, ∃ g : H → X, ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,E) ∞ g (b x) ∧
    ∀ᶠ y in 𝓝 x, g (b y) = y
  equiv : Equivariant b

structure Full (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (b : X → H) : Prop extends Realized E b where
  spans : Submodule.span ℝ (Set.range b) = ⊤

omit [FiniteDimensional ℝ E] in
theorem projected [V.HasOrthogonalProjection] (h : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ b)
    (hp : ∀ p, Captures E b V p) (he : ∀ e : X ≃ᵢ X, ∃ U : H ≃ₗᵢ[ℝ] H,
      (∀ x, U (b x) = b (e x)) ∧ V.map U.toLinearEquiv.toLinearMap = V) :
    Realized E (V.orthogonalProjectionOnto ∘ b) where
  smooth x := (contMDiffAt_iff_contDiffAt.mpr
    V.orthogonalProjectionOnto.contDiff.contDiffAt).comp x (h x)
  inj := by
    intro x y he
    apply (hp (x,y) ?_).1
    rw [← V.starProjection_apply_eq_zero_iff,map_sub,sub_eq_zero]
    exact congrArg Subtype.val he
  inverse x := by
    obtain ⟨g,hg,hk,hU⟩ := (hp (x,x) (by simp)).2
    have hr (y : X) : g (V.starProjection (b y)) = g (b y) :=
      (hk _ _ (V.sub_starProjection_mem_orthogonal _)).symm
    refine ⟨g ∘ V.subtypeL,?_,?_⟩
    · have hV : ContMDiffAt 𝓘(ℝ,V) 𝓘(ℝ,H) ∞ V.subtypeL (V.orthogonalProjectionOnto (b x)) :=
        contMDiffAt_iff_contDiffAt.mpr V.subtypeL.contDiff.contDiffAt
      have h' : ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,E) ∞ g (V.starProjection (b x)) := by
        let f := fun u => u + (b x - V.starProjection (b x))
        have h1 : ContDiffAt ℝ ∞ f (V.starProjection (b x)) := contDiffAt_id.add contDiffAt_const
        have h2 : f (V.starProjection (b x)) = b x := add_sub_cancel _ _
        have h3 : g = g ∘ f := by
          ext u
          exact (hk (f u) u (by simpa only [f,add_sub_cancel_left] using
            V.sub_starProjection_mem_orthogonal (b x))).symm
        rw [← h2] at hg
        exact (hg.comp _ (contMDiffAt_iff_contDiffAt.mpr h1)).congr_of_eventuallyEq
          (EventuallyEq.of_eq h3)
      exact h'.comp (f := V.subtypeL) (V.orthogonalProjectionOnto (b x)) hV
    filter_upwards [hU] with y hy using (hr y).trans hy
  equiv e := by
    obtain ⟨U,hU,hV⟩ := he e
    obtain ⟨R,hR⟩ := restrict_action U hV
    exact ⟨R,fun x => (hR (b x)).trans (congrArg _ (hU x))⟩

end
end PolarHeat.Representation
