/-
A reciprocal volume bound for the dimension of every stable low-frequency space.
-/
import PolarHeat.SpectralSlope
import PolarHeat.GradientDistance

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann.Modes
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {W W' : Submodule ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure] {r s : ℝ}

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {j : H →ₗ[ℝ] C(X,ℝ)}
    {B : ℝ} {A : H →ₗ[ℝ] H}

open Module Metric

theorem lipschitz (s : Symmetric E X) (q : Law μ) (p : System μ W j) (h : Stable E W)
    (hw : W ≤ cutoff E X B) (hB : 0 ≤ B) (x y : X) :
    |j (value j x) y - j (value j x) x| ≤ (B+1) * finrank ℝ H * dist y x := by
  refine s.spatial (h.smooth _ (p.mem _)) (fun z => ?_) y x
  have hz := q.pointwise p h hw (value j x) z
  rw [diagonal q p h] at hz
  refine (Real.sqrt_le_iff.mpr ⟨by positivity,hz.trans ?_⟩)
  rw [mul_pow]
  have hg : B ≤ (B+1)^2 := by nlinarith
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hg
    (sq_nonneg (finrank ℝ H : ℝ)))

theorem ball_bound (s : Symmetric E X) (q : Law μ) (p : System μ W j) (h : Stable E W)
    (hw : W ≤ cutoff E X B) (hB : 0 ≤ B) (x : X) :
    μ.real (ball x (1/(2*(B+1)))) * finrank ℝ H ≤ 4 := by
  let r := 1/(2*(B+1))
  let D := ball x r
  let k := j (value j x)
  let N := (finrank ℝ H : ℝ)
  have hn : 0 ≤ N := by positivity
  have hi (y : X) (hy : y ∈ D) (hpos : 0 < N) : N / 2 ≤ k y := by
    have hl := lipschitz s q p h hw hB x y
    rw [value_self q p h] at hl
    have hr := (lt_div_iff₀ (by positivity : 0 < 2*(B+1))).mp
      (show dist y x < 1/(2*(B+1)) from hy)
    change |k y - N| ≤ (B+1)*N*dist y x at hl
    linarith [(abs_le.mp hl).1,mul_lt_mul_of_pos_right hr hpos]
  rcases hn.eq_or_lt with hn|hn
  · change _ * N ≤ _
    rw [← hn,mul_zero]
    norm_num
  have hm : (∫ y, D.indicator (fun _ => (N/2)^2) y ∂μ) ≤ ∫ y, k y * k y ∂μ := by
    refine integral_mono ((integrable_const _).indicator measurableSet_ball)
      (g := fun y => k y * k y) (Walk.int (k.continuous.mul k.continuous) μ) ?_
    intro y
    by_cases hy : y ∈ D
    · simp only [Set.indicator_of_mem hy,← sq]
      exact pow_le_pow_left₀ (by positivity) (hi y hy hn) 2
    rw [Set.indicator_of_notMem hy]
    exact mul_self_nonneg _
  have hh : (∫ y, k y * k y ∂μ) = N := by
    rw [show k = j (value j x) from rfl,← p.dot,real_inner_self_eq_norm_sq,diagonal q p h]
  rw [hh,integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul] at hm
  change μ.real D * N ≤ 4
  apply le_of_mul_le_mul_right _ hn
  linarith

end
end PolarHeat.Riemann.Modes
