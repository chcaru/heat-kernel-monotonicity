/-
Volume-preserving isometries lift orthogonally to square-integrable distance profiles.
-/
import PolarHeat.FiniteModel
import PolarHeat.DistanceSignals
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Representation
namespace Signal

variable {X : Type} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsFiniteMeasure μ]

def image (μ : Measure X) [IsFiniteMeasure μ] (χ : ContDiffBump (0:ℝ)) : X → Lp ℝ 2 μ :=
  ContinuousMap.toLp 2 μ ℝ ∘ fields χ

theorem lift (h : ∀ e : X ≃ᵢ X, μ.map e = μ) (χ : ContDiffBump (0:ℝ)) :
    Equivariant (image μ χ) := by
  intro e
  have he : MeasurePreserving e μ μ := ⟨e.continuous.measurable,h e⟩
  have hs : MeasurePreserving e.symm μ μ := ⟨e.symm.continuous.measurable,h e.symm⟩
  let U : Lp ℝ 2 μ →ₗᵢ[ℝ] Lp ℝ 2 μ := Lp.compMeasurePreservingₗᵢ ℝ e.symm hs
  have hu : Function.Surjective U := by
    intro g
    refine ⟨Lp.compMeasurePreserving e he g,?_⟩
    apply Lp.ext
    refine (Lp.coeFn_compMeasurePreserving _ hs).trans ?_
    refine (hs.quasiMeasurePreserving.ae_eq (Lp.coeFn_compMeasurePreserving g he)).trans ?_
    exact Eventually.of_forall fun y => by simp only [Function.comp_apply,e.apply_symm_apply]
  refine ⟨LinearIsometryEquiv.ofSurjective U hu,fun x => ?_⟩
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving (image μ χ x) hs).trans ?_
  refine (hs.quasiMeasurePreserving.ae_eq (ContinuousMap.coeFn_toLp
    (p := 2) (𝕜 := ℝ) μ (fields χ x))).trans ?_
  apply EventuallyEq.trans _ (ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ (fields χ (e x))).symm
  filter_upwards with y
  change cutoff χ (dist x (e.symm y) ^ 2 / 2) = cutoff χ (dist (e x) y ^ 2 / 2)
  rw [← e.dist_eq x (e.symm y),e.apply_symm_apply]

end Signal

end
end PolarHeat.Riemann
