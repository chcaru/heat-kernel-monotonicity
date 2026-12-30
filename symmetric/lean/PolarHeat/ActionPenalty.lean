/-
Integrate an error majorant in which the heat density already appears.
-/
import PolarHeat.ResidualBound

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {u v f g : ℝ → X → ℝ} {t : ℝ}

variable [CompactSpace X] [MeasurableSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    {s b : ℝ} {x : X} {ε : ℝ}

variable {A B : ℝ → X → ℝ}

variable {z w : ℝ}

variable [BorelSpace X]

lemma action_penalty (k : HeatKernel E μ K) (hf : Continuous (f s))
    (hv : Continuous (v s)) (ht : 0 < t) {c d : ℝ}
    (h : ∀ y, K t x y * (2 * |f s y|) ≤ K t x y * (c * v s y) + d) :
    2 * |action μ K (f s) t x| ≤ c * action μ K (v s) t x + d := by
  haveI := k.volume.1
  have ha := (k.row ht x).mul ((continuous_const (y := (2:ℝ))).mul hf.abs)
  have hb := (k.row ht x).mul ((continuous_const (y := c)).mul hv)
  refine (mul_le_mul_of_nonneg_left (action_abs k hf ht.le x) two_pos.le).trans ?_
  rw [← action_smul k hf.abs 2 ht.le,← action_smul k hv c ht.le,action,action,if_neg ht.ne',
    if_neg ht.ne']
  have hh := integral_mono (μ := μ) (ha.integrable_of_hasCompactSupport (.of_compactSpace _))
    ((hb.add (continuous_const (y := d))).integrable_of_hasCompactSupport (.of_compactSpace _)) h
  simp only [Pi.add_apply] at hh
  rw [integral_add (hb.integrable_of_hasCompactSupport (.of_compactSpace _)) (integrable_const _),integral_const,
    probReal_univ,one_smul] at hh
  exact hh
end
end PolarHeat.Riemann
