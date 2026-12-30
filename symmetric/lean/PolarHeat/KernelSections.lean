/-
View a continuous heat kernel section as a real L² vector.
-/
import PolarHeat.ShiftedHeatSeries
import PolarHeat.ClassicalSemigroup
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X}

variable [CompactSpace X] {K : ℝ → X → X → ℝ} {t u : ℝ} {x y : X}

namespace HeatKernel
variable (k : HeatKernel E μ K)

open Representation
variable [IsProbabilityMeasure μ] {s : ℝ}
    (bal : ∀ t, 0 < t → ∀ x y, K t x y = K t y x)

def sectionAt (t : ℝ) (x : X) : C(X,ℝ) :=
  if ht : 0 < t then ⟨K t x,k.row ht x⟩ else 0

omit [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
theorem section_apply (ht : 0 < t) (x y : X) : k.sectionAt t x y = K t x y := by
  simp [sectionAt,ht]

omit [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
theorem sections (t : ℝ) : Continuous (k.sectionAt t) := by
  by_cases ht : 0 < t
  · apply ContinuousMap.continuous_of_continuous_uncurry
    simpa only [k.section_apply ht] using! k.continuous t ht
  rw [show k.sectionAt t = fun _ => 0 by ext; simp [sectionAt,ht]]
  exact continuous_const

def signal (t : ℝ) (x : X) : Lp ℝ 2 μ := ContinuousMap.toLp 2 μ ℝ (k.sectionAt t x)

theorem signal_cont (t : ℝ) : Continuous (k.signal t) :=
  (ContinuousMap.toLp 2 μ ℝ).continuous.comp (k.sections t)

def operator (t : ℝ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := moment μ (k.signal (t/2))

omit [FiniteDimensional ℝ E] in
theorem integral_inner (μ : Measure X) [IsFiniteMeasure μ] (f g : C(X,ℝ)) :
    ⟪ContinuousMap.toLp 2 μ ℝ f,ContinuousMap.toLp 2 μ ℝ g⟫ = ∫ x, f x * g x ∂μ := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ f,
    ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℝ) μ g] with x hf hg
  rw [hf,hg]
  simp [RCLike.inner_apply,mul_comm]

end HeatKernel
end
end PolarHeat.Riemann
