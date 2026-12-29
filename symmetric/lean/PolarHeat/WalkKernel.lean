/-
A metric characterization of the normalized heat kernel. Use a final
small Gaussian to recover a density after first taking a weak limit.
The generator convention for each step is Δ.
-/
import PolarHeat.InvariantVolume

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Walk
noncomputable section

open MeasureTheory Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h s t ε C : ℝ} {a b : X} {f g : X → ℝ} {K F : ℝ → X → X → ℝ}


/-- Take n+1 equal steps for total time t. -/
def walk (μ : Measure X) (t : ℝ) (n : ℕ) := (step μ (t/(n+1:ℝ)))^[n+1]

def probe (μ : Measure X) (t s : ℝ) (x y : X) (n : ℕ) :=
  walk μ t n (density μ s y) x

def Limit (μ : Measure X) (K : ℝ → X → X → ℝ) : Prop :=
  ∀ t, 0 < t → ∀ x y, ∃ a : ℝ → ℝ,
    Tendsto a (𝓝[>] (0:ℝ)) (𝓝 (K t x y)) ∧
      ∀ s, 0 < s → Tendsto (probe μ t s x y) atTop (𝓝 (a s))

/-- Intrinsic to the metric on a compact homogeneous space with
Borel sets. Positivity is kept explicit for the order comparisons. -/
def Heat (K : ℝ → X → X → ℝ) : Prop :=
  (∀ t, 0 < t → ∀ x y, 0 < K t x y) ∧
  ∃ (μ : Measure X) (_ : IsProbabilityMeasure μ) (_ : μ.IsOpenPosMeasure),
    Uniform μ ∧ Limit μ K

omit [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
lemma Limit.unique (k : Limit μ K) (l : Limit μ F) (ht : 0 < t) : K t = F t := by
  funext x y
  obtain ⟨a,ha,he⟩ := k _ ht x y
  obtain ⟨b,hb,hf⟩ := l _ ht x y
  apply tendsto_nhds_unique_of_eventuallyEq ha hb
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact tendsto_nhds_unique (he _ hs) (hf _ hs)

theorem Heat.unique (k : Heat K) (l : Heat F) (ht : 0 < t) : K t = F t := by
  obtain ⟨-,μ,hμ,oμ,u,hk⟩ := k
  obtain ⟨-,ν,hν,oν,v,hl⟩ := l
  obtain rfl := u.unique v
  exact hk.unique hl ht
end
end PolarHeat.Walk
