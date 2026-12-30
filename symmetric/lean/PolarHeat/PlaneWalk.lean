/-
Recover all metric walk estimates from purely spatial logarithmic control.
-/
import PolarHeat.PoleGradient
import PolarHeat.GaussianInput

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE MeasureTheory Metric Module Deck

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M} {x : V}

variable {K : ℝ → X → X → ℝ}

omit [MetricSpace X] in
theorem heat_doubling {a : X} {d A : ℝ} (hA : 0 < A)
    (hv : Tendsto (fun t : ℝ => t^d * K t a a) (𝓝[>] 0) (𝓝 A)) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), K t a a ≤ D * K (2*t) a a := by
  refine ⟨4 * (2:ℝ)^d,by positivity,?_⟩
  have ht : Tendsto (fun t : ℝ => 2*t) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using! (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (0:ℝ))
        ((show Continuous (fun t : ℝ => 2*t) by fun_prop).tendsto 0))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_pos (by norm_num) (show 0 < t from ht)
  filter_upwards [hv.eventually (gt_mem_nhds (show A < 2*A by linarith)),
    (hv.comp ht).eventually (lt_mem_nhds (half_lt_self hA)),self_mem_nhdsWithin] with t hu hl hp
  change 0 < t at hp
  change A/2 < (2*t)^d * K (2*t) a a at hl
  rw [Real.mul_rpow (by norm_num) hp.le] at hl
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hp d)
  linarith

theorem LogControl.estimates (h : LogControl (onFlat T K)) (g : RadialMetric R T)
    (fixed : ∀ (e : X ≃ᵢ X) t, 0 < t → ∀ a b, K t (e a) (e b) = K t a b)
    {d A : ℝ} (hA : 0 < A)
    (hv : Tendsto (fun t : ℝ => t^d * K t T.pole T.pole) (𝓝[>] 0) (𝓝 A))
    (upper : ∀ ε : ℝ, 0 < ε → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x y,
      |K t x y| ≤ exp ((ε - dist x y ^ 2)/(4*t))) :
    ∃ a D B r, Walk.Estimates K a D B r := by
  have ev (s) (hs : 0 < s) : Function.Even (onFlat T K s) := by
    intro v
    have a := fixed (T.rev 0) s hs (T.chart 0) (T.chart v)
    rw [T.reversed,T.reversed,zero_add,sub_zero,zero_sub,M.center _ _ T.mem] at a
    exact a
  obtain ⟨D,hD,hd⟩ := heat_doubling (K := K) (a := T.pole) hA hv
  refine ⟨T.pole,D,h.B,min h.r (M.r/2),hD,h.positive,lt_min h.radius (half_pos M.positive),
    hd,?_,upper⟩
  filter_upwards [h.quadratic ev,self_mem_nhdsWithin] with t hq ht a b hab
  obtain ⟨f,hf,v,hv,rfl⟩ := M.around _ _ ((le_min_iff.mp hab).2.trans_lt (half_lt_self M.positive))
  have he : dist a (f v) = ‖v‖ := by
    have H := M.small _ _ hf v 0 (by simpa)
    simpa only [M.center _ _ hf,sub_zero,dist_comm (f v)] using H
  rw [he] at hab ⊢
  obtain ⟨e,rfl⟩ := g.conjugate _ _ hf
  have hh := fixed e t ht (T.chart 0) (T.chart v)
  have hc := M.center _ _ hf
  rw [Function.comp_apply,M.center _ _ T.mem] at hc
  rw [M.center _ _ T.mem,hc] at hh
  rw [Function.comp_apply,hh]
  have hf' := hq v (le_min_iff.mp hab).1
  rw [onFlat,onFlat,M.center _ _ T.mem] at hf'
  exact hf'

end
end PolarHeat.Riemann
