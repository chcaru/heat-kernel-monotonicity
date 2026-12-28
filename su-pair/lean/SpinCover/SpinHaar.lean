/-
Haar probability and its pushforward to the special orthogonal group.
-/
import SpinCover.SpinMinimum

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory MeasureTheory.Measure

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

def haar (n : ℕ) : Measure (GroupEl n) := haarMeasure ⊤

instance : IsProbabilityMeasure (haar n) :=
  ⟨haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (GroupEl n)))⟩

instance : IsHaarMeasure (haar n) := isHaarMeasure_haarMeasure _

instance : IsMulRightInvariant (haar n) := by
  constructor
  intro a
  let μ := (haar n).map (· * a)
  have hm : IsProbabilityMeasure μ := isProbabilityMeasure_map
    (continuous_id.mul (continuous_const (y := a))).aemeasurable
  have hu : μ (⊤ : TopologicalSpace.PositiveCompacts (GroupEl n)) = 1 := measure_univ
  exact (haarMeasure_unique μ ⊤).trans (by rw [hu,one_smul]; rfl)

theorem integrable {f : GroupEl n → ℝ} (hf : Continuous f) : Integrable f (haar n) :=
  hf.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem push (hn : 0 < n) : (haar n).map cover = probability (realForm n) := by
  let μ := (haar n).map cover
  have hm : IsProbabilityMeasure μ := isProbabilityMeasure_map cover_cont.aemeasurable
  have hu : μ (⊤ : TopologicalSpace.PositiveCompacts (Base n)) = 1 := measure_univ
  have hh : IsHaarMeasure μ := isHaarMeasure_map (haar n) cover cover_cont (cover_onto hn)
    (by simp)
  exact (haarMeasure_unique μ ⊤).trans (by rw [hu,one_smul];rfl)

theorem push_apply (hn : 0 < n) {F : Base n → ℝ} (hF : Continuous F) :
    (∫ g, F (cover g) ∂haar n) = ∫ y, F y ∂probability (realForm n) := by
  rw [← push hn,integral_map cover_cont.aemeasurable hF.aestronglyMeasurable]
end
end HeatKernel.Spin
