/-
Pass from the diagonal log expansion to varying-source derivative limits in a full metric neighborhood.
-/
import PolarHeat.LogSpeed
import PolarHeat.DiagonalGradient
import PolarHeat.JointDeriv
import PolarHeat.MovingLog
import PolarHeat.BridgeControls

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open PDE MeasureTheory Metric Module Bridge

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M}
    {a b x y : X} {r t s h : ℝ}


variable {K : ℝ → X → X → ℝ} [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [CompactSpace X] [FiniteDimensional ℝ V]

namespace Bridge

variable {c : ℝ → X} {u m : ℝ}

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
lemma short_value {o : X} {D B : ℝ} (h : Walk.Estimates K o D B r)
    (ha : dist a x ≤ r) :
    Tendsto (fun t => 4*t*log (K t a x) - 4*t*log (K t o o)) (𝓝[>] 0)
      (𝓝 (-(dist a x ^ 2))) := by
  have ht : Tendsto (fun t : ℝ => 4*t*(B*dist a x ^ 2)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using! ((tendsto_nhdsWithin_of_tendsto_nhds
      (s := Set.Ioi (0:ℝ)) (tendsto_id (x := 𝓝 (0:ℝ)))).const_mul 4).mul_const (B*dist a x ^ 2)
  rw [← tendsto_sub_nhds_zero_iff]
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ ht
  filter_upwards [self_mem_nhdsWithin,h.correction] with t h₁ h₂
  change 0 < t at h₁
  have h₃ : 0 < 4*t := by positivity
  simp only [Function.comp_apply]
  rw [show 4*t*log (K t a x) - 4*t*log (K t o o) - -(dist a x ^ 2) =
    4*t*(log (K t a x) - log (K t o o) + dist a x ^ 2 / (4*t)) by field_simp;ring,
    abs_mul,abs_of_pos h₃]
  exact mul_le_mul_of_nonneg_left (h₂ _ _ ha) h₃.le

lemma speed_limit (p : LaplaceData μ K) (D : RadialMetric R T) (q : CentralForm R L)
    (d : SpeedComparison (onFlat T K))
    (k : Bridge.Semigroup μ K c) (hc : Continuous c) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ s r, dist (c (s+r)) (c s) ≤ B * |r|) :
    ∃ ρ > (0:ℝ), ∀ a : X, dist a (c 0) < ρ → ∃ e : ℝ,
      Tendsto (fun z : ℝ × ℝ × X => logSpeed K c z.1 z.2.1 z.2.2)
        (𝓝[>] (0:ℝ) ×ˢ 𝓝 ((0:ℝ),a)) (𝓝 e) := by
  obtain ⟨ρ,hρ,hh⟩ := d
  refine ⟨ρ,hρ,?_⟩
  intro a ha
  refine joint_cauchy (y := ((0:ℝ),a)) (g := fun t (z : ℝ × X) => logSpeed K c t z.1 z.2)
    (fun _ ht => (logSpeed_cont p k ht hc).continuousAt) ?_
  intro ε hε
  let m := ε/(B+1)
  have hm : 0 < m := by unfold m; positivity
  have hm' : m*B < ε := by
    have hh : m*(B+1) = ε := div_mul_cancel₀ _ (by positivity)
    linarith
  obtain ⟨δ,hδ,hd⟩ := hh _ hm
  have hv : Continuous (fun z : ℝ × X => dist (c z.1) z.2) := by fun_prop
  rw [dist_comm] at ha
  refine ⟨δ,hδ,?_⟩
  filter_upwards [(hv.tendsto (0,a)).eventually (gt_mem_nhds ha)] with z hz t ht u hu
  exact (logSpeed_step (a := z.2) (s := z.1) (r := ρ) (m := m) p D q k hc hb ht.1 hu.1 (hd _ ht _ hu) hz).trans_lt hm'

theorem near_joint (p : LaplaceData μ K) (D : RadialMetric R T) (q : CentralForm R L)
    (d : SpeedComparison (onFlat T K))
    (k : Bridge.Semigroup μ K c) (hc : Continuous c) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ s r, dist (c (s+r)) (c s) ≤ B * |r|) :
    ∃ ρ > (0:ℝ), ∀ a, dist a (c 0) < ρ → JointLaw K c a := by
  obtain ⟨ρ,hρ,h⟩ := speed_limit p D q d k hc hB hb
  obtain ⟨o,D',C,r,H⟩ := p.estimates
  refine ⟨min ρ r,lt_min hρ H.radius,fun a ha => ?_⟩
  obtain ⟨e,he⟩ := h a (lt_min_iff.mp ha).1
  have hf : Continuous (fun s => dist a (c s)) := by fun_prop
  have hv : ∀ᶠ s in 𝓝 (0:ℝ), Tendsto
      (fun t => 4*t*log (K t a (c s)) - 4*t*log (K t o o)) (𝓝[>] 0)
      (𝓝 (-(dist a (c s) ^ 2))) := by
    filter_upwards [(hf.tendsto 0).eventually (gt_mem_nhds (lt_min_iff.mp ha).2)] with s hs
    exact short_value H hs.le
  obtain ⟨hd,ht⟩ := joint_deriv (g := logSpeed K c) (u := fun s => -(dist a (c s)^2))
    (f := fun t s => 4*t*log (K t a (c s)) - 4*t*log (K t o o))
    (fun t ht s => (logSpeed_deriv k ht s a).sub_const _) hv he
  exact ⟨-e,by simpa only [Pi.neg_def,neg_neg] using hd.neg,by rw [neg_neg]; exact ht⟩

end Bridge
end
end PolarHeat
