/-
Local doubling and the squared metric derivative determine the distance at all sufficiently short times.
-/
import PolarHeat.SymmetricGeodesic

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open Geometry
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

namespace ChordAtlas

lemma linear_distance {f : ℝ → ℝ} {d : ℝ} (h : ∀ t, 0 ≤ f t) (hd : 0 ≤ d)
    (hs : Tendsto (fun t => f t ^ 2 / t^2) (𝓝[≠] 0) (𝓝 (d^2)))
    (he : ∀ᶠ t in 𝓝 (0:ℝ), f (2*t) = 2*f t) :
    ∀ᶠ t in 𝓝 (0:ℝ), f t = |t| * d := by
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp he
  filter_upwards [Metric.ball_mem_nhds _ hr] with t ht
  by_cases hz : t = 0
  · subst t
    have g := he.self_of_nhds
    rw [mul_zero] at g
    rw [abs_zero,zero_mul];linarith
  let a := fun n : ℕ => (1/2:ℝ)^n
  have hp (n) : 0 < a n := by unfold a; positivity
  have ha : Tendsto (fun n => a n * t) atTop (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun n => mul_ne_zero (hp n).ne' hz⟩
    simpa only [zero_mul] using
      (show Tendsto a atTop (𝓝 0) from
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).mul_const t
  have hn (n : ℕ) : f (a n * t) = a n * f t := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      have hl : a (n+1)*t ∈ Metric.ball (0:ℝ) r := by
        rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_of_pos (hp _)]
        rw [Metric.mem_ball,Real.dist_eq,sub_zero] at ht
        exact (mul_le_of_le_one_left (abs_nonneg t)
          (pow_le_one₀ (by norm_num) (by norm_num))).trans_lt ht
      have hi := show f (2 * (a (n+1)*t)) = 2*f (a (n+1)*t) from hb hl
      have hu : 2 * a (n+1) = a n := by unfold a;rw [pow_succ];ring
      rw [← mul_assoc,hu,ih,← hu] at hi
      linarith
  have hl : Tendsto (fun n => f (a n*t)^2 / (a n*t)^2) atTop (𝓝 (f t^2/t^2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    rw [hn,mul_pow,mul_pow,mul_div_mul_left _ _ (pow_ne_zero _ (hp _).ne')]
  have hm := (div_eq_iff (pow_ne_zero 2 hz)).mp (tendsto_nhds_unique hl (hs.comp ha))
  apply (sq_eq_sq₀ (h t) (mul_nonneg (abs_nonneg t) hd)).mp
  rw [hm,mul_pow,sq_abs,mul_comm]

end ChordAtlas
end
end PolarHeat.Riemann
