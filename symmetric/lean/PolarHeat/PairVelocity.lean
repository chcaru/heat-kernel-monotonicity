/-
Control arbitrary-source derivatives on a geodesic by radial derivatives on the flat, including singular axes.
-/
import PolarHeat.InvariantSlope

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

namespace Bridge
variable {v : V} {F : X → X → ℝ}


lemma radial_slope {g : V → ℝ} {A : V →L[ℝ] ℝ} {B : ℝ} (h : HasFDerivAt g A v)
    (hb : ‖A‖ < B) : ∀ᶠ u in 𝓝 v, |g u - g v| ≤ B * ‖u-v‖ := by
  filter_upwards [h.isLittleO.def (sub_pos.mpr hb)] with u hu
  change ‖g u - g v - A (u-v)‖ ≤ (B-‖A‖)*‖u-v‖ at hu
  rw [← Real.norm_eq_abs]
  linarith [A.le_opNorm (u-v),norm_sub_norm_le (g u - g v) (A (u-v))]

lemma derivative_bound {g : ℝ → ℝ} (h : HasDerivAt g r 0)
    (hb : ∀ᶠ u in 𝓝[>] (0:ℝ), |g u - g 0| ≤ t * u) : |r| ≤ t := by
  apply le_of_tendsto h.tendsto_slope_zero_right.abs
  filter_upwards [hb,self_mem_nhdsWithin] with u hu hp
  change 0 < u at hp
  rw [zero_add,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hp]
  exact (inv_mul_le_iff₀ hp).mpr (hu.trans_eq (mul_comm _ _))

theorem EquivariantPair.velocity_regular (h : EquivariantPair F) (D : RadialMetric R T)
    (hf : Free R v) (hv : D.Stable v) (e : X ≃ᵢ X) {c : ℝ → X} (he : e T.pole = c 0)
    (hc : Continuous c) (hs : ∀ s : ℝ, dist (c s) (c 0) ≤ t * |s|)
    (hd : HasDerivAt (fun s => F (e (T.chart v)) (c s)) r 0)
    {C m : ℝ} (hC : 0 ≤ C) (hl : ∀ y z, |F T.pole y - F T.pole z| ≤ C * dist y z)
    (hu : ∃ A : V →L[ℝ] ℝ, HasFDerivAt (fun u => F T.pole (T.chart u)) A v ∧ ‖A‖ < m) :
    |r| ≤ m * t := by
  obtain ⟨A,ha,hm⟩ := hu
  obtain ⟨B,hb,hb'⟩ := exists_between hm
  have hp := (norm_nonneg _).trans hb.le
  have hslope := h.slope D hf hv hp hC hb' hl (by
    filter_upwards [radial_slope ha hb,Metric.ball_mem_nhds v M.positive] with u hu hu'
    rw [mem_ball,dist_eq_norm] at hu'
    rw [M.small _ _ T.mem _ _ hu']
    exact hu)
  obtain ⟨q,_,hq⟩ := half_point T.S M.joining (e (T.chart v)) (c 0)
  let k := (T.S.reflection M.joining q).trans e.symm
  have hk : k (e (T.chart v)) = T.pole := by
    change e.symm (T.S.flip q (e (T.chart v))) = T.pole
    rw [hq,← he,e.symm_apply_apply]
  have hk' : k (c 0) = T.chart v := by
    change e.symm (T.S.flip q (c 0)) = T.chart v
    rw [← hq,T.S.involution M.joining q _,e.symm_apply_apply]
  have ht : Tendsto (fun s => k (c s)) (𝓝[>] (0:ℝ)) (𝓝 (T.chart v)) := by
    rw [← hk']
    exact ((k.continuous.comp hc).tendsto 0).mono_left nhdsWithin_le_nhds
  apply derivative_bound hd
  filter_upwards [ht.eventually hslope,self_mem_nhdsWithin] with s hu hs'
  rw [← hk'] at hu
  rw [← hk,h,h,k.dist_eq] at hu
  refine hu.trans ?_
  have hu' := mul_le_mul_of_nonneg_left (hs s) (hp.trans hb'.le)
  rwa [abs_of_pos (show 0 < s from hs'),← mul_assoc] at hu'

theorem EquivariantPair.velocity [FiniteDimensional ℝ V] (h : EquivariantPair F)
    (D : RadialMetric R T) (q : CentralForm R L) (e : X ≃ᵢ X)
    {c : ℝ → X} (he : e T.pole = c 0) (hc : Continuous c)
    (hs : ∀ s : ℝ, dist (c s) (c 0) ≤ t * |s|)
    {g : X → ℝ} (hd : ∀ a, HasDerivAt (fun s => F a (c s)) (g a) 0) (hg : Continuous g)
    {C m : ℝ} (hC : 0 ≤ C) (hl : ∀ y z, |F T.pole y - F T.pole z| ≤ C * dist y z)
    (hu : ∀ᶠ w in 𝓝 v, ∃ A : V →L[ℝ] ℝ,
      HasFDerivAt (fun u => F T.pole (T.chart u)) A w ∧ ‖A‖ < m) :
    |g (e (T.chart v))| ≤ m * t := by
  obtain ⟨u,hu',hl'⟩ := mem_closure_iff_seq_limit.mp (D.dense_stable q v)
  apply le_of_tendsto ((hg.tendsto _).comp ((e.continuous.tendsto _).comp
    ((T.continuous.tendsto _).comp hl'))).abs
  filter_upwards [hl'.eventually hu] with n hn
  exact h.velocity_regular D (hu' n).1 (hu' n).2 e he hc hs (hd _) hC hl hn

end Bridge
end
end PolarHeat
