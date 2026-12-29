/-
A small ball carries at least a constant times the reciprocal heat amplitude.
The bound is uniform over the space and uses no volume expansion.
-/
import PolarHeat.IntrinsicHeat

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Walk
noncomputable section
open MeasureTheory Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ]
    {h s t c d A B D r : ℝ} {a b : X} {K : ℝ → X → X → ℝ}

lemma bump_split (μ : Measure X) [IsProbabilityMeasure μ] (hc : 0 < c) (ht : 0 < t) (x : X) :
    volumeAt μ (c*t) x ≤ μ.real (ball x (sqrt t)) + 8*c*volumeAt μ (2*(c*t)) x := by
  let U := ball x (sqrt t)
  have h₁ : Integrable (U.indicator (fun _ => (1:ℝ))) μ :=
    (integrable_const _).indicator measurableSet_ball
  have h₂ := (int (bump_row (2*(c*t)) x) μ).const_mul (8*c)
  have hv : ∫ y, U.indicator (fun _ => (1:ℝ)) y ∂μ = μ.real U := by
    rw [integral_indicator measurableSet_ball,setIntegral_const,smul_eq_mul,mul_one]
  refine (integral_mono (int (bump_row (c*t) x) μ) (h₁.add h₂) (fun y => ?_)).trans_eq ?_
  · change bump _ _ y ≤ U.indicator _ y + 8*c*bump _ _ y
    by_cases hy : y ∈ U
    · rw [Set.indicator_of_mem hy]
      exact (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
        (sq_nonneg _)) (by positivity))).trans (le_add_of_nonneg_right
          (mul_nonneg (by positivity) (positive ..).le))
    rw [Set.indicator_of_notMem hy,zero_add]
    have he : sqrt t ≤ dist x y := by rwa [dist_comm,← not_lt]
    have hq := sq_sqrt ht.le
    have ha : t ≤ dist x y ^ 2 := by nlinarith [sqrt_nonneg t]
    apply le_of_mul_le_mul_left _ ht
    refine (mul_le_mul_of_nonneg_right ha (positive ..).le).trans
      ((bump_broaden (by positivity) x y).trans_eq ?_)
    ring
  · simp only [Pi.add_apply]
    rw [integral_add h₁ h₂, hv, integral_const_mul];rfl

lemma dilate_zero (hc : 0 < c) : Tendsto (fun t : ℝ => c*t) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
  · simpa only [mul_zero,id] using!
      (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi 0) (tendsto_id (x := 𝓝 (0:ℝ)))).const_mul c
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact mul_pos hc (show 0 < t from ht)

lemma Estimates.norm_range (e : Estimates K a D B r) (p : Kernel μ K) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, (1:ℝ)/2 ≤ K t a a * volumeAt μ t x ∧
      K t a a * volumeAt μ t x ≤ 2 := by
  obtain ⟨C,hC,hh⟩ := e.control p
  filter_upwards [hh.normalize p hC,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/(4*C) by positivity))] with t h ht x
  have hl := abs_le.mp (h x)
  unfold amp at hl
  have hy := (lt_div_iff₀ (show 0 < 4*C by positivity)).mp ht
  constructor <;> nlinarith

lemma Estimates.mass_lower (e : Estimates K a D B r) (p : Kernel μ K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x,
      1/4 ≤ K (c*t) a a * μ.real (ball x (sqrt t)) := by
  have hd := e.ratio
  let c := (64*D)⁻¹
  have hc : 0 < c := by unfold c; positivity
  refine ⟨c,hc,?_⟩
  have st := dilate_zero hc
  filter_upwards [st.eventually (e.norm_range p),
    ((dilate_zero two_pos).comp st).eventually (e.norm_range p),
    st.eventually e.double,self_mem_nhdsWithin] with t h₁ h₂ h₃ ht x
  change 0 < t at ht
  have hh := ((h₁ x).1).trans (mul_le_mul_of_nonneg_left (bump_split μ hc ht x)
    (p.pos _ (mul_pos hc ht) _ _).le)
  have hv := ((h₂ x).2)
  have hq : 0 ≤ volumeAt μ (2*(c*t)) x := integral_nonneg fun y => (positive ..).le
  have hb : K (c*t) a a * (8*c*volumeAt μ (2*(c*t)) x) ≤ 1/4 := by
    refine (mul_le_mul_of_nonneg_right h₃ (by positivity : 0 ≤ 8*c*volumeAt μ (2*(c*t)) x)).trans ?_
    rw [show D * K (2*(c*t)) a a * (8*c*volumeAt μ (2*(c*t)) x) =
      (K (2*(c*t)) a a * volumeAt μ (2*(c*t)) x)/8 by unfold c;field_simp;ring]
    exact (div_le_div_of_nonneg_right hv (by norm_num : (0:ℝ) ≤ 8)).trans_eq (by norm_num)
  linarith

lemma Estimates.sqrt_lower (e : Estimates K a D B r) (p : Kernel μ K) (ha : 0 < A)
    (hl : Tendsto (fun t : ℝ => t ^ d * K t a a) (𝓝[>] 0) (𝓝 A)) :
    ∃ U : ℝ, 0 < U ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x,
      U * t ^ d ≤ μ.real (ball x (sqrt t)) := by
  obtain ⟨c,hc,hh⟩ := e.mass_lower p
  refine ⟨c^d/(8*A),by positivity,?_⟩
  filter_upwards [hh,(dilate_zero hc).eventually (hl.eventually (gt_mem_nhds
    (show A < 2*A by linarith))),self_mem_nhdsWithin] with t ht hu hp x
  change 0 < t at hp
  change (c*t)^d * K (c*t) a a < 2*A at hu
  apply le_of_mul_le_mul_right _ (p.pos _ (mul_pos hc hp) a a)
  rw [mul_comm (μ.real _)]
  refine le_trans ?_ (ht x)
  rw [mul_rpow hc.le hp.le] at hu
  field_simp
  linarith
end
end PolarHeat.Walk
