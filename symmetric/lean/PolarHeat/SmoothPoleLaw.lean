/-
Joint smoothness at a pair with first component the pole, using a smooth local logarithm and the ambient representation.
-/
import PolarHeat.PoleLogarithm
import PolarHeat.OrbitGroup
import PolarHeat.GeometricOrbit
import PolarHeat.IsometrySmooth

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (x : X)
open Geometry Parameters

variable {D : TangentSpace 𝓘(ℝ,E) x →L[ℝ] H →L[ℝ] H}
    (d : (R.pair h x).SideCorrection D)

local notation "I" => 𝓘(ℝ,E)
local notation "T" => TangentSpace 𝓘(ℝ,E) x
local notation "q" => R.orbit h x

theorem product_pole (y : X) :
    ContMDiffAt ((I).prod I) I ∞ (fun p : X × X => d.product q p.1 p.2) (x,y) := by
  obtain ⟨l,hl,he⟩ := R.pole_logarithm h x
  let F : T →L[ℝ] H →L[ℝ] H := (R.pair h x).P + D
  let G := fun p : X × X => d.product q p.1 p.2
  have hf : ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,H →L[ℝ] H) ∞ (NormedSpace.exp ∘ F) :=
    contMDiff_iff_contDiff.mpr (MatrixFlow.smooth.comp F.contDiff)
  have ha : ContMDiffAt ((I).prod I) 𝓘(ℝ,H →L[ℝ] H) ∞
      ((NormedSpace.exp ∘ F) ∘ l ∘ Prod.fst) (x,y) :=
    (hf _).comp _ (hl.comp (x,y) (contMDiff_fst _))
  have hb : ContMDiffAt ((I).prod I) 𝓘(ℝ,H) ∞ (b ∘ G) (x,y) := by
    apply (ha.clm_apply ((h.smooth.comp contMDiff_snd) _)).congr_of_eventuallyEq
    filter_upwards [(continuous_fst.tendsto (x,y)).eventually he] with p hp
    change (q).b (d.product q p.1 p.2) = _
    change (q).exp (l p.1) = p.1 at hp
    have ez := d.product_left q (l p.1) p.2
    rw [hp] at ez
    rw [ez]
    exact (q).action (d.left_mem (l p.1)) p.2
  have hc : ContinuousAt G (x,y) :=
    (h.smooth.continuous.isClosedEmbedding h.inj).isEmbedding.continuousAt_iff.mpr hb.continuousAt
  obtain ⟨g,hg,hU⟩ := h.inverse (G (x,y))
  apply (hg.comp (x,y) hb).congr_of_eventuallyEq
  filter_upwards [hc.eventually hU] with z hz using hz.symm

end Reflections
end
end PolarHeat.Riemann
