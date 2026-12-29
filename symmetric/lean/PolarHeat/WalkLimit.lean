/-
Uniform error propagation over arbitrarily many steps. This proves
the metric characterization, including the time normalization.
-/
import PolarHeat.HeatUniformity

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Walk
noncomputable section

open MeasureTheory Metric

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    {μ ν : Measure X} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {h s t ε C : ℝ} {a b : X} {f g : X → ℝ} {K F : ℝ → X → X → ℝ}


variable [μ.IsOpenPosMeasure]

lemma Uniform.iter (u : Uniform μ) (p : Kernel μ K) (d : Error μ K C)
    (hf : Continuous f) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n : ℕ, ∀ x,
      |(step μ h)^[n] f x - propagate μ K (h*n) f x| ≤ h*n*ε := by
  have hC := d.positive
  obtain ⟨δ,hδ,hd⟩ := u.slices p d hf (show 0 < ε/2/C by positivity)
  obtain ⟨B,hB,hb⟩ := bounded hf
  filter_upwards [d.one he hB hδ,self_mem_nhdsWithin] with h ht hh n
  change 0 < h at hh
  have hc (n : ℕ) : Continuous ((step μ h)^[n] f) := by
    induction n with
    | zero => exact hf
    | succ n ih => rw [Function.iterate_succ_apply'];exact u.continuous hh ih
  induction n with
  | zero => simp [propagate]
  | succ n ih =>
    intro x
    have hs : 0 ≤ h*n := by positivity
    have hu := ht x (p.row hh x) _ (p.cont hs hf) (p.bound hs hf hb) (hd _ hs x)
    rw [← p.add hh hs hf] at hu
    have hv := contraction (μ := μ) h (hc n) (p.cont hs hf) ih x
    rw [Function.iterate_succ_apply',Nat.cast_succ,show h*((n:ℝ)+1) = h+h*n by ring]
    exact (abs_sub_le _ (step μ h (propagate μ K (h*n) f) x) _).trans
      (by rw [add_mul,add_comm];exact add_le_add hu hv)

lemma interval_steps (ht : 0 < t) :
    Tendsto (fun n : ℕ => t/(n+1:ℝ)) atTop (𝓝[>] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa [div_eq_mul_inv] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul t
  exact Eventually.of_forall fun n => show 0 < t/(n+1:ℝ) by positivity

theorem Uniform.limit (u : Uniform μ) (p : Kernel μ K) (d : Error μ K C)
    (ht : 0 < t) (hf : Continuous f) (x : X) :
    Tendsto (fun n => walk μ t n f x) atTop (𝓝 (act μ (K t x) f)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [(interval_steps ht).eventually
    (u.iter p d hf (show 0 < ε/2/t by positivity))] with n hn
  have h := hn (n+1) x
  rw [Nat.cast_succ,div_mul_cancel₀ _ (by positivity),propagate,if_neg ht.ne',
    mul_div_cancel₀ _ ht.ne'] at h
  rw [Real.dist_eq]
  exact lt_of_le_of_lt h (half_lt_self he)

theorem Uniform.heat (u : Uniform μ) (p : Kernel μ K) (d : Error μ K C) : Heat K := by
  refine ⟨p.pos,μ,inferInstance,inferInstance,u,?_⟩
  intro t ht x y
  refine ⟨fun s => step μ s (K t x) y,?_,?_⟩
  · apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [u.approx (p.row ht x).regular (half_pos he)] with s hs
    exact (Real.dist_eq ..).trans_lt ((hs y).trans_lt (half_lt_self he))
  intro s _
  have he : step μ s (K t x) y = act μ (K t x) (density μ s y) :=
    integral_congr_ae (Eventually.of_forall fun _ => mul_comm _ _)
  simp only [he]
  exact u.limit p d ht (row μ s y) x
end
end PolarHeat.Walk
