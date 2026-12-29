/-
An intrinsic competitor below the proposed length would violate the radial gradient bound.
-/
import PolarHeat.NormalBall

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]


open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval ENNReal
open Geometry.GeodesicFamily

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    {x : X} {U : E × E → C(I,E × E)} {L : E × E → E × E}


lemma normal_lower (H : Geometry.Normal (chartForm x) (chartAt E x x) U L) :
    ∀ᶠ p in 𝓝 (chartAt E x x,chartAt E x x),
      Real.sqrt (2 * Geometry.cost (chartForm x) L p) ≤
        dist ((chartAt E x).symm p.1) ((chartAt E x).symm p.2) := by
  let e := chartAt E x
  let A := Geometry.cost (chartForm x) L
  obtain ⟨r,hr,hu,ht⟩ := good_ball H
  have hm := mem_chart_source E x
  have hn := e.map_source hm
  have he : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := by
    have h := (e.symm.continuousAt hn).tendsto
    rwa [e.left_inv hm] at h
  have ha : Tendsto (fun p => Real.sqrt (2 * A p)) (𝓝 (e x,e x)) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (2:ℝ)) |>.mul
      H.cost_smooth.self_of_nhds.continuousAt.tendsto).sqrt
    rwa [H.stationary.self_of_nhds.2,mul_zero,Real.sqrt_zero] at h
  filter_upwards [ha.eventually (gt_mem_nhds (half_pos hr)),
    continuousAt_fst.eventually
      (he.eventually (Metric.ball_mem_nhds x (half_pos hr))),
    continuousAt_fst.eventually (e.open_target.mem_nhds hn),
    continuousAt_snd.eventually (e.open_target.mem_nhds hn),
    continuousAt_fst.eventually H.stationary] with p hsmall hfirst hp hq hz
  change dist (e.symm p.1) x < r/2 at hfirst
  change Real.sqrt (2 * A p) < r/2 at hsmall
  by_contra! hbad
  have hlt : riemannianEDist 𝓘(ℝ,E) (e.symm p.1) (e.symm p.2) <
      ENNReal.ofReal (Real.sqrt (2 * A p)) := by
    rw [← IsRiemannianManifold.out,edist_dist]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt dist_nonneg hbad)).mpr hbad
  obtain ⟨γ,h0,h1,hc,hl,_⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hlt zero_lt_one
  have hin := inside_short hc (show dist (γ 0) x < r/2 by rwa [h0])
    (hl.trans_le (ENNReal.ofReal_le_ofReal hsmall.le))
  have hγ := cost_le_length hc (hin.mono_right hu)
    (fun t h => ht (e.symm p.1) (hfirst.trans (half_lt_self hr)) (γ t) (hin h))
  rw [h0,h1,e.right_inv hp,e.right_inv hq] at hγ
  exact hl.not_ge (hγ hz.2)

end
end PolarHeat.Riemann
