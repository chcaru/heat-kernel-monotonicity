/-
Uniform spatial continuity of all time slices by contraction and
a single, fixed smoothing time.
-/
import PolarHeat.WalkSemigroup

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Walk
noncomputable section

open MeasureTheory Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h s t ε C : ℝ} {a b : X} {f g : X → ℝ} {K F : ℝ → X → X → ℝ}


lemma Uniform.initial [μ.IsOpenPosMeasure] (u : Uniform μ) (p : Kernel μ K) (d : Error μ K C)
    (hf : Continuous f) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ x, |propagate μ K h f x - f x| ≤ ε := by
  have hc := d.positive
  obtain ⟨B,hB,hb⟩ := bounded hf
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous hf) (ε/2/2/C) (by positivity)
  filter_upwards [u.approx hf (half_pos he),d.one (half_pos he) hB hδ,
    self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with h hu ht hh hs x
  have hw := ht x (p.row hh x) f hf hb (fun y hy => by
    have ha := hd (a := y) (b := x) (by rwa [dist_comm])
    exact (Real.dist_eq ..).symm.trans_le ha.le)
  rw [propagate,if_neg (ne_of_gt (show 0 < h from hh))]
  rw [abs_sub_comm] at hw
  exact (abs_sub_le _ (step μ h f x) _).trans (by nlinarith [hu x,show h<1 from hs])

lemma row_variation {p q : X → ℝ} (hp : Continuous p) (hq : Continuous q)
    (hf : Continuous f) {B δ : ℝ} (hb : ∀ x, |f x| ≤ B)
    (hv : ∀ x, |p x-q x| ≤ δ) :
    |act μ p f - act μ q f| ≤ δ*B := by
  have hi : Integrable (fun x => p x * f x) μ := int (hp.mul hf) μ
  have hj : Integrable (fun x => q x * f x) μ := int (hq.mul hf) μ
  rw [act,act,← integral_sub hi hj,← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ _ : X, δ*B ∂μ := by
      apply integral_mono (hi.sub hj).norm (integrable_const _)
      intro x
      change ‖p x * f x - q x * f x‖ ≤ δ*B
      rw [← sub_mul,Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hv _) (hb _) (abs_nonneg _) ((abs_nonneg _).trans (hv x))
    _ = _ := by simp

lemma Kernel.change (p : Kernel μ K) (hs : 0 ≤ s) (hh : 0 < h)
    (hf : Continuous f) (hv : ∀ x, |propagate μ K h f x - f x| ≤ ε) (x : X) :
    |propagate μ K (h+s) f x - propagate μ K s f x| ≤ ε := by
  rcases hs.eq_or_lt with e|e
  · simpa [← e,propagate] using hv x
  have ht := p.cont hh.le hf
  have ha := p.row e x
  rw [add_comm,p.add e hh.le hf x,show propagate μ K s f x = act μ (K s x) f by rw [propagate,if_neg e.ne']]
  have hm := ha.average (ht.sub hf) hv
  unfold act at hm ⊢
  simpa only [Pi.sub_apply,mul_sub,integral_sub (ha.int_mul ht) (ha.int_mul hf)] using hm

theorem Uniform.slices [μ.IsOpenPosMeasure] (u : Uniform μ) (p : Kernel μ K) (d : Error μ K C)
    (hf : Continuous f) (he : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ s, 0 ≤ s → ∀ x y, dist x y < δ →
      |propagate μ K s f y - propagate μ K s f x| ≤ ε := by
  obtain ⟨h,hu,hh⟩ := ((u.initial p d hf (show 0 < ε/3 by positivity)).and
    self_mem_nhdsWithin).exists
  change 0 < h at hh
  obtain ⟨B,hB,hb⟩ := bounded hf
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous (p.joint _ hh)) (ε/3/B) (by positivity)
  refine ⟨δ,hδ,?_⟩
  intro s hs x y hy
  have hw : |propagate μ K (h+s) f x - propagate μ K (h+s) f y| ≤ ε/3 := by
    rw [p.add hh hs hf,p.add hh hs hf]
    refine le_trans (row_variation (p.row hh x).regular (p.row hh y).regular
      (p.cont hs hf) (p.bound hs hf hb) (δ := ε/3/B) ?_) (div_mul_cancel₀ _ hB.ne').le
    intro z
    exact (Real.dist_eq ..).symm.trans_le (hd (a := (x,z)) (b := (y,z))
      (by simp [Prod.dist_eq,hy])).le
  rw [abs_le]
  constructor <;> linarith [abs_le.mp hw,abs_le.mp (p.change hs hh hf hu x),
    abs_le.mp (p.change hs hh hf hu y)]
end
end PolarHeat.Walk
