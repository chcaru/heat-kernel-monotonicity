/-
Averaging continuous fields on a compact part of the tangent cone. The Gaussian is put into the integrand.
-/
import PolarHeat.FaceExtraction
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.ContinuousMap.Ordered

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section


open MeasureTheory

variable {X : Type} [TopologicalSpace X]



structure Average (X : Type) [TopologicalSpace X] where
  val : C(X,ℝ) →ₗ[ℝ] ℝ
  mono : Monotone val
  one : val 1 = 1

noncomputable def averageMeasure [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] : Average X where
  val := {
    toFun := fun f => ∫ x, f x ∂μ
    map_add' := fun f g => integral_add
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
      (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g))
    map_smul' := fun a f => integral_const_mul a f }
  mono := fun f g h => integral_mono
    (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)) h
  one := by simp

namespace Average

variable (E : Average X) {f g : C(X,ℝ)}

lemma pos (h : ∀ x, 0 ≤ f x) : 0 ≤ E.val f := by
  simpa using E.mono (show 0 ≤ f from h)

lemma bound (h : ∀ x, |f x| ≤ g x) : |E.val f| ≤ E.val g := by
  rw [abs_le]
  constructor
  · simpa using E.mono (show -g ≤ f from fun x => (abs_le.mp (h x)).1)
  exact E.mono (show f ≤ g from fun x => (abs_le.mp (h x)).2)

lemma weighted {a b : ℝ} (h : ∀ x, |f x| ≤ a*g x+b) :
    |E.val f| ≤ a*E.val g+b := by
  have he : |E.val f| ≤ E.val (a • g + b • (1 : C(X,ℝ))) :=
    E.bound fun x => by simpa using h x
  simpa [E.one] using he

lemma upper {a b : ℝ} (h : ∀ x, f x ≤ a*g x+b) :
    E.val f ≤ a*E.val g+b := by
  have he := E.mono (show f ≤ a • g + b • (1 : C(X,ℝ)) from fun x => by
    simpa using h x)
  simpa [E.one] using he

end Average
end
end PolarHeat.Face
