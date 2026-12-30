/-
A power lower bound for small metric balls, including dimension zero.
-/
import PolarHeat.ChartStretch
import PolarHeat.ChartMass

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

theorem ProbabilityVolume.lower (v : ProbabilityVolume E μ) (x : X) :
    ∃ c : ℝ, 0 < c ∧ ∀ t : ℝ, 0 < t → t ≤ 1 →
      c * t^(finrank ℝ E) ≤ μ.real (ball x t) := by
  letI := borel E
  letI : BorelSpace E := ⟨rfl⟩
  haveI := v.1
  obtain ⟨C,hC,hv⟩ := v.2
  let e := chartAt E x
  let z := e x
  let a := density E x z
  have hz := e.map_source (mem_chart_source E x)
  have ha : 0 < a := at_pos hz
  obtain ⟨K,hK,hk⟩ := stretch_chart (E := E) x
  have hn : ∀ᶠ w in 𝓝 z, w ∈ e.target ∧ dist (e.symm w) x ≤ K * dist w z ∧
      a/2 < density E x w := (eventually_mem_set.mpr (e.open_target.mem_nhds hz)).and
        (hk.and ((at_cont hz).eventually (lt_mem_nhds (half_lt_self ha))))
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp hn
  let d := min δ (1/K)
  have hd : 0 < d := lt_min hδ (by positivity)
  let ν := (Measure.addHaar : Measure E)
  have hp : 0 < ν.real (ball 0 1) := ENNReal.toReal_pos
    (isOpen_ball.measure_pos ν (nonempty_ball.mpr one_pos)).ne' measure_ball_lt_top.ne
  let m := finrank ℝ E
  refine ⟨C*(a/2)*d^m*ν.real (ball 0 1),by positivity,fun t ht ht' => ?_⟩
  let U := ball z (d*t)
  have hr (w) (hw : w ∈ U) := h (y := w)
    (lt_of_lt_of_le (show dist w z < d*t from hw)
      ((mul_le_of_le_one_right hd.le ht').trans (min_le_left _ _)))
  have hU : U ⊆ e.target := fun w hw => (hr w hw).1
  have hB : e.symm '' U ⊆ ball x t := by
    rintro _ ⟨w,hw,rfl⟩
    have hk' : K * d ≤ 1 := (le_div_iff₀' hK).mp (min_le_right _ _)
    exact (hr w hw).2.1.trans_lt ((mul_lt_mul_of_pos_left hw hK).trans_le (by
      rw [← mul_assoc]
      exact mul_le_of_le_one_left ht.le hk'))
  have hm : ENNReal.ofReal (C*(a/2)) * ν U ≤ μ (e.symm '' U) := by
    rw [hv _ _ isOpen_ball hU]
    refine le_trans ?_ (setLIntegral_mono' isOpen_ball.measurableSet
      (f := fun _ => ENNReal.ofReal (C*(a/2))) (fun w hw =>
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hr _ hw).2.2.le hC.le)))
    rw [lintegral_const,Measure.restrict_apply_univ]
  apply le_trans _ (ENNReal.toReal_mono (measure_ne_top μ _) (hm.trans (measure_mono hB)))
  rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),show U = ball z (d*t) from rfl,
    ν.addHaar_ball_of_pos z (mul_pos hd ht),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),mul_pow]
  unfold m Measure.real
  exact le_of_eq (by ring)
end
end PolarHeat.Riemann
