/-
The atlas makes multiplication and inversion smooth. More generally a
map into SU(n) is smooth if its matrix entries form a smooth map.
-/
import MetricHeat.Atlas
import Mathlib.Geometry.Manifold.Algebra.LieGroup

open Finset Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.MetricHeat
noncomputable section
open Turns Geometric

variable {n : ℕ}

open scoped Manifold
variable {d : ℕ} {B : Fin d → Mat n}

theorem Axes.from_ambient (h : Axes B) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] (f : M → SU n) :
    letI := h.atlasData
    ContMDiff I 𝓘(ℝ,Mat n) ∞ (fun y => (f y).val) →
    ContMDiff I 𝓘(ℝ,Params d) ∞ f := by
  letI := h.atlasData
  intro hf x
  rw [contMDiffAt_iff_target]
  have hc : Continuous f := continuous_induced_rng.mpr hf.continuous
  refine ⟨hc.continuousAt,?_⟩
  have hz := (localCoord_smooth B (f x)).contMDiffAt.comp x (f := fun y => (f y).val) (hf x)
  exact hz

theorem Axes.lie (h : Axes B) :
    letI := h.atlasData
    LieGroup 𝓘(ℝ,Params d) ∞ (SU n) := by
  letI := h.atlasData
  refine { toContMDiffMul := { toIsManifold := h.manifold,contMDiff_mul := ?_ },
           contMDiff_inv := ?_ }
  · apply h.from_ambient
    letI : ContMDiffMul 𝓘(ℝ,Mat n) ∞ (Mat n) := by
      constructor
      rw [← modelWithCornersSelf_prod,chartedSpaceSelf_prod]
      exact contMDiff_iff_contDiff.mpr (contDiff_fst.mul contDiff_snd)
    exact (h.inclusion.comp contMDiff_fst).mul (h.inclusion.comp contMDiff_snd)
  apply h.from_ambient
  have hs : ContMDiff 𝓘(ℝ,Mat n) 𝓘(ℝ,Mat n) ∞ star :=
    contMDiff_iff_contDiff.mpr (starL' ℝ : Mat n ≃L[ℝ] Mat n).contDiff
  exact hs.comp h.inclusion

end
end HeatKernel.FirstFoot.MetricHeat
