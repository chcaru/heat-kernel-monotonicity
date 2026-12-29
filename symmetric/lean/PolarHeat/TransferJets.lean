/-
Both the leading term and the first correction can be tested using only joint interior limits.
-/
import PolarHeat.DriftAlongRay

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

open PDE
open scoped ContDiff

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {P : Patch V X}
    {q d y x : V} {G : ℝ → V → ℝ} {ε : ℝ}


namespace Conjugation

variable {h : V → ℝ} (c : Conjugation P R G h) (g : OffRay R G P.q)
include c g

lemma tangent_transfer :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ᶠ z in P.center ε,
      ⟪P.d,P.logGrad ε z⟫ = jac R (P.q+P.y z.2) P.d + drift G P.d (P.endPoint ε z) := by
  filter_upwards [c.transfer g,at_ray c.slope,at_ray c.local_form] with ε ht hs hq
  filter_upwards [ht,(P.space_limit ε).eventually hs,(P.space_limit ε).eventually hq]
    with z hz hh hq'
  rw [hz.2,hh,mul_div_cancel_right₀ _ hq'.1.ne']

lemma first : P.First (rational R P.d P.q) := by
  filter_upwards [g,c.tangent_transfer g,at_ray c.tangent.near,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds zero_lt_one)] with ε he ht hc he'
  have hj := hc.self_of_nhds.jac_continuous.tendsto.comp (P.space_limit ε)
  have hd := (he.2 P.d).comp (P.endpoint_limit he')
  have hl := (hj.add hd).const_mul (1-ε)
  rw [conjugate_slope,rational_scale _ _ _ _ (sub_pos.mpr he').ne'] at hl
  apply hl.congr'
  filter_upwards [ht] with z hz
  rw [hz];rfl

lemma second {F : V → ℝ} (hc : Correction R G P.q P.d F) :
    P.Second (rational R P.d) (fun ε => (1-ε)^2 * F ((1-ε) • P.q)) := by
  filter_upwards [c.tangent_transfer g,hc,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds zero_lt_one)] with ε ht hh he
  apply (((hh.comp (P.endpoint_limit he))).const_mul ((1-ε)^2)).congr'
  filter_upwards [ht,(P.shrink_time ε).eventually self_mem_nhdsWithin] with z hz hp
  have hu : 0 < z.1 := hp
  have hv := sub_pos.mpr he
  rw [hz,← conjugate_slope]
  simp only [Function.comp_apply,Patch.endPoint]
  rw [show z.1 - ε*z.1 = (1-ε)*z.1 by ring]
  field_simp
  ring

theorem early [CompactSpace X] (hb : P.Control)
    (hn : ampSlope R P.q P.d ≠ 0) : Early G P.q P.d := by
  apply hb.first c.observable (c.first g)
  rw [← conjugate_slope]
  exact ne_of_apply_ne (fun z => z - jac R P.q P.d) (by simpa using hn)

theorem early_next [CompactSpace X] (hb : P.Control) {F : V → ℝ}
    (hc : Correction R G P.q P.d F) (hf : ContinuousAt F P.q) (hn : F P.q ≠ 0)
    (hl : P.LinearPart (rational R P.d) (jac R P.q P.d)) : Early G P.q P.d := by
  refine hb.second c.observable (c.second g hc) hl ?_ hn
  have he : Tendsto (fun ε : ℝ => (1-ε)^2) (𝓝[>] 0) (𝓝 1) := by
    simpa using! ((show Continuous (fun ε : ℝ => (1-ε)^2) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)).tendsto
  simpa only [one_mul,Function.comp_def] using! he.mul (hf.tendsto.comp (ray_limit P.q))

end Conjugation
end
end PolarHeat.Face
