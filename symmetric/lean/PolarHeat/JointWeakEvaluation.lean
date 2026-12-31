/-
The contraction estimate upgrades weak space-time continuity to continuity with the test as an additional variable.
-/
import PolarHeat.AllInitialData

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X]
open Geometry Metric

namespace PointFlow
variable (P : PointFlow E X) [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] (v : ProbabilityVolume E μ) {t : ℝ}

include v

theorem joint_read {J : Type*} [TopologicalSpace J] {x : J → X} {s : J → ℝ}
    {f : J → C(X,ℝ)} (hx : Continuous x) (hs : Continuous s) (hf : Continuous f) :
    Continuous (fun j => P.S (x j) (max (s j) 0) (f j)) := by
  apply continuous_iff_continuousAt.mpr
  intro j
  have he : Continuous (fun y => P.S (x y) (max (s y) 0) (f j)) :=
    (P.solves v (f j)).continuous.comp_continuous
      ((hs.max continuous_const).prodMk hx) (fun y => ⟨le_max_right (s y) 0,Set.mem_univ _⟩)
  apply tendsto_of_tendsto_of_dist he.continuousAt.tendsto
  have h₁ := ((continuous_const (y:=f j)).dist hf).continuousAt (x:=j)
  rw [ContinuousAt,dist_self] at h₁
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁
    (fun _ => dist_nonneg)
  intro y
  simp only [dist_eq_norm,← map_sub]
  exact ((P.S (x y) (max (s y) 0)).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (P.contract _ _))

end PointFlow

end
end PolarHeat.Riemann.Diffusion
