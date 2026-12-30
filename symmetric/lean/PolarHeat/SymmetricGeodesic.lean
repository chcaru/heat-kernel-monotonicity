/-
The metric speed and the midpoint identity give exact radial distances near zero and complete geodesics.
-/
import PolarHeat.RaySpeed

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (x : X) (v : TangentSpace 𝓘(ℝ,E) x)

theorem dyadic (hd : ∀ s : ℝ, |s| ≤ 1 → dist x (R.Exp h x (s • v)) < R.r) :
    dist x (R.Exp h x v) = ‖v‖ := by
  let a := fun n : ℕ => (1/2:ℝ)^n
  have hp (n) : 0 < a n := by unfold a; positivity
  have ha : Tendsto a atTop (𝓝[≠] (0 : ℝ)) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num),
     Eventually.of_forall fun n => (hp n).ne'⟩
  have hn (n : ℕ) : dist x (R.Exp h x (a n • v)) = a n * dist x (R.Exp h x v) := by
    induction n with
    | zero => simp [a]
    | succ n ih =>
      have ht := R.doubling h x (a (n+1) • v) (hd _ (by
        rw [abs_of_pos (hp _)]
        exact pow_le_one₀ (by norm_num) (by norm_num)))
      have hs : 2 * a (n+1) = a n := by
        rw [show a (n+1) = a n * (1/2) from pow_succ _ n]
        ring
      rw [smul_smul,hs,ih,← hs] at ht
      linarith
  have hl : Tendsto (fun n => dist x (R.Exp h x (a n • v)) ^ 2 / (a n)^2)
      atTop (𝓝 (dist x (R.Exp h x v)^2)) := by
    apply tendsto_const_nhds.congr'
    filter_upwards with n
    rw [hn,mul_pow,mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ (hp _).ne')]
  exact (sq_eq_sq₀ dist_nonneg (norm_nonneg v)).mp
    (tendsto_nhds_unique hl ((R.ray_speed h x v).comp ha))

theorem distance_near :
    ∀ᶠ w in 𝓝 (0 : TangentSpace 𝓘(ℝ,E) x), dist x (R.Exp h x w) = ‖w‖ := by
  have hc := (R.Exp_smooth h x).continuous.tendsto 0
  rw [R.Exp_zero h] at hc
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp (hc.eventually (Metric.ball_mem_nhds x R.positive))
  filter_upwards [Metric.ball_mem_nhds _ hr] with w hw
  apply R.dyadic
  intro s hs
  rw [dist_comm]
  apply hb
  rw [Metric.mem_ball,dist_zero_right,norm_smul,Real.norm_eq_abs]
  rw [Metric.mem_ball,dist_zero_right] at hw
  exact (mul_le_of_le_one_left (norm_nonneg _) hs).trans_lt hw

theorem geodesic :
    Geodesic ‖v‖ (fun t => R.Exp h x (t • v)) := by
  intro t
  have hc : Tendsto (fun s : ℝ => s • v) (𝓝 0) (𝓝 0) := by
    have hh : Continuous (fun s : ℝ => s • v) := by fun_prop
    simpa using hh.tendsto 0
  obtain ⟨r,hr,he⟩ := Metric.mem_nhds_iff.mp (hc.eventually (R.distance_near h x))
  refine ⟨r/2,half_pos hr,?_⟩
  intro s hs w hw
  have hm : w-s ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,← Real.dist_eq]
    exact (dist_triangle_right w s t).trans_lt (by
      rw [Metric.mem_ball] at hw hs
      linarith)
  rw [R.along,show dist x (R.Exp h x ((w-s) • v)) = ‖(w-s) • v‖ from he hm,
    norm_smul,Real.norm_eq_abs,abs_sub_comm]

end Reflections

end
end PolarHeat.Riemann
