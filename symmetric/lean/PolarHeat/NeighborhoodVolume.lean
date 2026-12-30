/-
A positive lower volume constant uniform in a neighborhood, including dimension zero.
-/
import PolarHeat.ChartComparison
import PolarHeat.BallVolume

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Metric Module

open scoped ENNReal
open Volume

variable [MeasurableSpace X] {μ : Measure X}

theorem ProbabilityVolume.near_lower (v : ProbabilityVolume E μ) (x : X) :
    ∃ S ∈ 𝓝 x, ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ p ∈ S,
      c * t^(finrank ℝ E) ≤ μ.real (ball p t) := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  haveI := v.1
  obtain ⟨C,hC,hv⟩ := v.2
  let e := chartAt E x
  let z := e x
  let a := density E x z
  have hx := mem_chart_source E x
  have hz := e.map_source hx
  have ha : 0 < a := at_pos hz
  obtain ⟨P,L,H⟩ := local_shot (E := E) x
  obtain ⟨K,hK,hk⟩ := H.comparable
  have hn : ∀ᶠ q in 𝓝 (z,z), q.2 ∈ e.target ∧
      dist (e.symm q.2) (e.symm q.1) ≤ K * dist q.2 q.1 ∧ a/2 < density E x q.2 := by
    filter_upwards [hk,continuousAt_snd.eventually (e.open_target.mem_nhds hz),
      continuousAt_snd.eventually ((at_cont hz).eventually (lt_mem_nhds
        (half_lt_self ha)))] with q hq hu hi
    exact ⟨hu,hq.1,hi⟩
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp hn
  let d := min (δ/2) (1/K)
  have hd : 0 < d := lt_min (half_pos hδ) (by positivity)
  let ν := (Measure.addHaar : Measure E)
  have hp : 0 < ν.real (ball 0 1) := ENNReal.toReal_pos
    (isOpen_ball.measure_pos ν (nonempty_ball.mpr one_pos)).ne' measure_ball_lt_top.ne
  let m := finrank ℝ E
  refine ⟨e.source ∩ e ⁻¹' ball z (δ/2),inter_mem (e.open_source.mem_nhds hx)
    ((e.continuousAt hx).preimage_mem_nhds (ball_mem_nhds _ (half_pos hδ))),
    C*(a/2)*d^m*ν.real (ball 0 1),by positivity,fun t ht ht' p hp => ?_⟩
  let U := ball (e p) (d*t)
  have hz' : dist (e p) z < δ/2 := hp.2
  have hr (w) (hw : w ∈ U) := h (y := (e p,w)) (by
    rw [Prod.dist_eq,max_lt_iff]
    have hi : dist w (e p) < δ/2 := lt_of_lt_of_le (show dist w (e p) < d*t from hw)
      ((mul_le_of_le_one_right hd.le ht').trans (min_le_left _ _))
    exact ⟨by linarith,(dist_triangle w (e p) z).trans_lt (by linarith)⟩)
  have hU : U ⊆ e.target := fun w hw => (hr w hw).1
  have hB : e.symm '' U ⊆ ball p t := by
    rintro _ ⟨w,hw,rfl⟩
    have hk' : K * d ≤ 1 := (le_div_iff₀' hK).mp (min_le_right _ _)
    have hu : dist (e.symm w) p ≤ K * dist w (e p) := by
      simpa only [e.left_inv hp.1] using (hr w hw).2.1
    exact hu.trans_lt ((mul_lt_mul_of_pos_left hw hK).trans_le (by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left ht.le hk'))
  have hm : ENNReal.ofReal (C*(a/2)) * ν U ≤ μ (e.symm '' U) := by
    rw [hv _ _ isOpen_ball hU]
    refine le_trans ?_ (setLIntegral_mono' isOpen_ball.measurableSet
      (f := fun _ => ENNReal.ofReal (C*(a/2))) (fun w hw =>
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hr _ hw).2.2.le hC.le)))
    rw [lintegral_const,Measure.restrict_apply_univ]
  apply le_trans _ (ENNReal.toReal_mono (measure_ne_top μ _) (hm.trans (measure_mono hB)))
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),show U = ball (e p) (d*t) from rfl,
    ν.addHaar_ball_of_pos (e p) (mul_pos hd ht),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),mul_pow]
  unfold m Measure.real
  exact le_of_eq (by ring)
end
end PolarHeat.Riemann
