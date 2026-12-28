/-
Ambient patches and the differential in translated tangent coordinates.
-/
import ClassicalGroups.SplitDifferential

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]


structure Atlas (E V : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] where
  K : Set E
  compact : IsCompact K
  move : E → V → E
  smooth : ContDiff ℝ ∞ (Function.uncurry move)
  zero : ∀ x, move x 0 = x
  stay : ∀ x v, move x v ∈ K ↔ x ∈ K
  chart : ∀ x ∈ K, ∃ u : E → V, u x = 0 ∧ ∀ᶠ y in 𝓝 x,
    ContDiffAt ℝ ∞ u y ∧ (y ∈ K → move x (u y) = y)

namespace Atlas

variable (D : Atlas E V)
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

def diff (f : E → W) (x : E) := fderiv ℝ (f ∘ D.move x) 0

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem smooth_move (x : E) : ContDiff ℝ ∞ (D.move x) :=
  D.smooth.comp (contDiff_const.prodMk contDiff_id)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem smooth_diff {f : E → W} (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (D.diff f) :=
  (partial_smooth (g := fun x => f ∘ D.move x) (hf.comp D.smooth)).comp
    (contDiff_id.prodMk contDiff_const)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem derivative {f : E → W} (hf : ContDiff ℝ ∞ f) (x : E) :
    HasFDerivAt (f ∘ D.move x) (D.diff f x) 0 :=
  (((hf.comp (D.smooth_move x)).differentiable (by simp)) 0).hasFDerivAt

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] in
theorem along {f : E → W} (hf : ContDiff ℝ ∞ f) {x : E} (hx : x ∈ D.K)
    {y : V} (h : D.diff f (D.move x y) = 0) : fderiv ℝ (f ∘ D.move x) y = 0 := by
  obtain ⟨u,hu,hc⟩ := D.chart _ ((D.stay x y).mpr hx)
  have hy := (D.smooth_move x).continuous.tendsto y
  have he : f ∘ D.move x =ᶠ[𝓝 y] (f ∘ D.move (D.move x y)) ∘ (u ∘ D.move x) := by
    filter_upwards [hy.eventually hc] with z hz
    exact congrArg f (hz.2 ((D.stay x z).mpr hx)).symm
  have ha := D.derivative hf (D.move x y)
  rw [h,← hu] at ha
  have hb := (hc.self_of_nhds.1.differentiableAt (by simp)).hasFDerivAt.comp y
    (((D.smooth_move x).differentiable (by simp)) y).hasFDerivAt
  rw [he.fderiv_eq,(ha.comp y hb).fderiv]
  simp

end Atlas
end
end HeatKernel.ClassicalGroups.Matching
