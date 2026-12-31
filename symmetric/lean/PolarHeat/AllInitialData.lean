/-
Subtract nonnegative data to solve for every continuous initial value, with the heat operator represented by a single kernel.
-/
import PolarHeat.EvolutionFromData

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

def kernel (μ : Measure X) [IsProbabilityMeasure μ] (t : ℝ) (x y : X) :=
  field E μ (P.S x) t y

include v
theorem solves (f : C(X,ℝ)) : Solution E (P.read f) := by
  let g : C(X,ℝ) := ‖f‖ • 1
  have hg (x) : 0 ≤ g x := by simp [g]
  have hf (x) : 0 ≤ (f+g) x := by
    have he := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs,abs_le] at he
    simpa [g,add_comm] using (neg_le_iff_add_nonneg'.mp he.1)
  have he : P.read f = fun s x => P.read (f+g) s x - P.read g s x := by
    funext s x
    simp [read]
  rw [he]
  exact (P.nonnegative v _ hf).sub (P.nonnegative v _ hg)

theorem cauchy (f : C(X,ℝ)) : Solution E (action μ (P.kernel μ) f) := by
  have he (s : ℝ) (hs : 0 ≤ s) : action μ (P.kernel μ) f s = P.read f s := by
    funext x
    rcases hs.eq_or_lt with rfl|h
    · simp only [action,if_pos,at_zero]
    rw [action,if_neg h.ne']
    exact ((P.good x).density v (positive_eval x) h f).symm
  have b := P.solves v f
  constructor
  · exact b.continuous.congr (fun _ h => congrFun (he _ h.1) _)
  · intro s hs
    rw [he s hs.le]
    exact b.twice s hs
  intro s hs x
  rw [he s hs.le]
  apply (b.equation s hs x).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hs] with r hr using congrFun (he r hr.le) x

theorem symmetric (ht : 0 < t) (x y : X) : P.kernel μ t x y = P.kernel μ t y x := by
  have h := (P.good y).dual v (P.good x) (positive_eval y) (positive_eval x) ht
  change Vary.pack (field E μ (P.S x)) t y = Vary.pack (field E μ (P.S y)) t x at h
  rw [(P.good x).pack_field v (positive_eval x) ht,
    (P.good y).pack_field v (positive_eval y) ht] at h
  exact h

end PointFlow

end
end PolarHeat.Riemann.Diffusion
