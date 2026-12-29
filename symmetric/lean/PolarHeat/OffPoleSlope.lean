/-
Off-pole spatial decay from the ordinary upper heat bound. No off-cut differentiation is used.
-/
import PolarHeat.SpectralCurvature
import PolarHeat.HeatUpper
import PolarHeat.RootInvariance

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE MeasureTheory Metric Module Deck

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M} {x : V}

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite


variable {K : ℝ → X → X → ℝ} [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [CompactSpace X] [FiniteDimensional ℝ V]
    {a : X} {D B r t : ℝ}


lemma shrink_time : Tendsto (fun t : ℝ => t/2) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa using! (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
      ((show Continuous (fun t : ℝ => t/2) by fun_prop).tendsto 0))
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact half_pos (show 0 < t from ht)

def slopeBound (e t : ℝ) := exp (-e/(4*t)) + (2/t)*exp (-e/(4*t))

lemma slopeBound_zero {e : ℝ} (he : 0 < e) :
    Tendsto (slopeBound e) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have h := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    (tendsto_inv_nhdsGT_zero.const_mul_atTop (show 0 < e/4 by positivity))).const_mul (8/e)
  have h' : Tendsto (fun t => (2/t)*exp (-e/(4*t))) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    change 0 < t at ht
    dsimp only [Function.comp_apply]
    rw [show -(e/4*t⁻¹) = -e/(4*t) by field_simp]
    field_simp;norm_num
  unfold slopeBound
  simpa only [add_zero] using! (Bridge.exponential_decay he).add h'

omit [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
lemma slope_control (p : SpectralSpace M μ K (onFlat T K)) (k : Walk.Kernel μ K)
    (h : Walk.Estimates K a D B r) {e : ℝ} (he : 0 < e) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y, 5*e ≤ dist T.pole (T.chart y)^2 →
      ‖fderiv ℝ (onFlat T K t) y‖ ≤ slopeBound e t := by
  obtain ⟨A,hA⟩ := p.expansion
  filter_upwards [self_mem_nhdsWithin,h.upper _ he,shrink_time.eventually (h.upper _ he)]
    with t ht ht' hh y hy
  change 0 < t at ht
  let u := exp (-(3*e)/(4*t))
  have hp (z) : 0 < onFlat T K t z := k.pos t ht _ _
  have hc (z v : V) (hv : ‖v‖ = 1) :
      |second (onFlat T K t) z v v| ≤ 2/t * onFlat T K (t/2) 0 := by
    rw [hA _ ht,hA _ (half_pos ht)]
    exact A.positive.curvature ht _ _ hv
  have h₀ : 0 < onFlat T K (t/2) 0 := k.pos _ (half_pos ht) _ _
  refine le_trans (positive_gradient (by rw [hA _ ht];exact A.spectrum.twice ht) hp
    (by positivity) hc (show 0 < u from exp_pos _) y) (add_le_add ?_ ?_)
  · refine le_trans (div_le_div_of_nonneg_right
      ((le_abs_self _).trans (ht' T.pole (T.chart y))) (exp_pos _).le) ?_
    unfold u
    rw [← exp_sub,exp_le_exp,← sub_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine le_trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (hh T.pole (T.chart 0))) (exp_pos _).le) ?_
  unfold u
  rw [M.center _ _ T.mem,dist_self,← exp_add,exp_le_exp]
  exact le_of_eq (by field_simp;ring)

omit [BorelSpace X] [CompactSpace X] [IsProbabilityMeasure μ] in
lemma off_pole (p : SpectralSpace M μ K (onFlat T K)) (k : Walk.Kernel μ K)
    (h : Walk.Estimates K a D B r) (hx : x ∉ L) :
    Tendsto (fun z : ℝ × V => ‖fderiv ℝ (onFlat T K z.1) z.2‖)
      ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 x) (𝓝 0) := by
  have hd : 0 < dist T.pole (T.chart x) := by
    obtain ⟨z,hz,hz'⟩ := M.nearest T.mem x
    rw [hz',norm_pos_iff]
    exact sub_ne_zero.mpr (fun h => hx (h.symm ▸ hz.1))
  let e := dist T.pole (T.chart x)^2 / 6
  have he : 0 < e := by unfold e;positivity
  have hy : ∀ᶠ y in 𝓝 x, 5*e ≤ dist T.pole (T.chart y)^2 :=
    ((continuous_const.dist T.continuous).pow 2).continuousAt
      (le_mem_nhds (show 5*e < dist T.pole (T.chart x)^2 by unfold e;linarith [sq_pos_of_pos hd]))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((slopeBound_zero he).comp tendsto_fst) (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [tendsto_fst.eventually (slope_control p k h he),tendsto_snd.eventually hy]
    with z hz hy'
  exact hz _ hy'
end
end PolarHeat
