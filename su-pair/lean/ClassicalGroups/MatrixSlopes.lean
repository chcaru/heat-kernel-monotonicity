/-
Right exponential slopes and differentiated slopes in the translated atlas.
-/
import ClassicalGroups.MatrixMatching

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set


variable {G : Type} [Group G] [TopologicalSpace G]
  {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {L : Submodule ℝ A}

open FirstFoot.MetricHeat

namespace MatrixData

variable (D : MatrixData G L)

variable [IsTopologicalGroup G] [CompactSpace G]

theorem directional {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {F : A → W} (hf : ContDiff ℝ ∞ F) (P : A) (X : L) :
    HasDerivAt (fun s : ℝ => F (P * NormedSpace.exp (s • (X:A)))) (D.scene.diff F P X) 0 := by
  have hc : HasDerivAt (fun s : ℝ => s • X) X 0 := by
    simpa using (hasDerivAt_id' (0:ℝ)).smul_const X
  have hd := D.scene.derivative hf P
  have he : HasFDerivAt (F ∘ D.scene.move P) (D.scene.diff F P) ((0:ℝ) • X) := by
    rwa [zero_smul]
  exact he.comp_hasDerivAt 0 hc

theorem mixed {F : A → ℝ} (hf : ContDiff ℝ ∞ F) (P : A) (X Y : L) :
    D.scene.diff (fun A => D.scene.diff F A Y) P X =
      D.scene.diff (D.scene.diff F) P X Y := by
  let e := ContinuousLinearMap.apply ℝ ℝ Y
  have h := D.scene.derivative (D.scene.smooth_diff hf) P
  have hh := (e.hasFDerivAt.comp 0 h).fderiv
  exact DFunLike.congr_fun hh X

end MatrixData
end
end HeatKernel.ClassicalGroups.Matching
