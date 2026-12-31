/-
Near its pole a cutoff trial differs from the leading Gaussian by a quadratic spatial error and a linear time error.
-/
import PolarHeat.ApproxAtCenter
import PolarHeat.CompactPatchEstimate

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric
variable {G : E → E → Form E} {F : E → E → X} {Z : E × E → E} {r d : ℝ}

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)

namespace Moving.Patch

variable {χ : E → ℝ} {S : Set E} {a : E} {y : X} {t : ℝ} {n m : ℕ}
    (b : Moving.Patch x G F Z r d χ S)

open Real

local notation "o" => chartAt E x x
include b

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
lemma origin_eq : F o 0 = x := by
  rw [b.base _ b.center,(chartAt E x).left_inv (mem_chart_source E x)]

omit [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] in
theorem trial_near (n : ℕ) :
    ∃ A > 0, ∃ ρ > 0, ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y, dist y x < ρ →
      |trial G F r χ n o t y - comparisonWeight (halfDim E) t (dist y x ^ 2)| ≤
        A*(t+dist y x ^ 2)*comparisonWeight (halfDim E) t (dist y x ^ 2) := by
  have w := b.window o b.center
  obtain ⟨A,hA,ρ,hρ,hh⟩ := w.normalized.approx_quadratic
    (show ∀ᶠ a in 𝓝 (0:E), G o a a = innerSL ℝ a from
      (w.domain.eventually_mem w.origin).mono w.radial) n
  obtain ⟨s,hs,hχ⟩ := Metric.mem_nhds_iff.mp b.cutoff.near
  refine ⟨A,hA,min d (min s ρ),lt_min b.moving.small (lt_min hs hρ),?_⟩
  filter_upwards [hh,self_mem_nhdsWithin] with t ht (hp : 0 < t) y hy
  obtain ⟨hd,hu⟩ := lt_min_iff.mp hy
  obtain ⟨hz,he,_⟩ := b.log o b.center y hd
  let z := Z (o,chartAt E x y)
  have hd' : dist y x = ‖z‖ := by
    simpa only [z,b.origin_eq,he] using w.distance z hz
  rw [hd'] at hu
  have hc : χ z = 1 := hχ (by simpa using (lt_min_iff.mp hu).1)
  rw [hd',← he,trial,w.value hz,Geometry.cutoff,hc,one_mul,kernelSum,leader_eq,
    comparisonWeight]
  have h₁ := ht z (lt_min_iff.mp hu).2
  let W := comparisonWeight (halfDim E) t (‖z‖^2)
  have hw : 0 < W := by unfold W comparisonWeight; positivity
  change |W * approx (G o) n t z - W| ≤ _ * W
  rw [← show (approx (G o) n t z - 1)*W = W * approx (G o) n t z - W by ring,
    abs_mul,abs_of_pos hw]
  exact mul_le_mul_of_nonneg_right h₁ hw.le

end Moving.Patch

end
end PolarHeat.Riemann
