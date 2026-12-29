/-
The radial transport correction changes only the bounded first-order coefficient and the quadratic remainder.
-/
import PolarHeat.ScaledTaylor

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


namespace Patch

lemma correction_bound {B : V → ℝ} (hb : ContDiff ℝ ∞ B) (he : ∀ x,P.B x = B (P.y x)) :
    P.LinearBound (fun _ => P.correction) 0 := by
  obtain ⟨K,t,ht,hk⟩ := (hb.contDiffAt (x := 0) |>.of_le
    (show (1:WithTop ℕ∞) ≤ ∞ by simp)).exists_lipschitzOnWith
  let C := |B 0| + 1
  have hc : 0 < C := by unfold C;positivity
  have hl : Tendsto (fun ε : ℝ => -(ε • P.q)) (𝓝[>] 0) (𝓝 0) := by
    simpa using! ((show Continuous (fun ε : ℝ => -(ε • P.q)) by fun_prop).continuousWithinAt
      (x := 0) (s := Set.Ioi 0)).tendsto
  have hm : ∀ᶠ y in 𝓝 (0:V), |B y| < C :=
    hb.continuous.continuousAt.abs.eventually (gt_mem_nhds (by unfold C;linarith))
  refine ⟨max C (‖P.d‖*K/2),by positivity,?_⟩
  filter_upwards [hl.eventually hm,hl.eventually (eventually_mem_set.mpr ht).eventually_nhds]
    with ε hh hv
  refine ⟨B (-(ε • P.q))/2,le_max_of_le_left ?_,?_⟩
  · rw [abs_div,abs_of_pos (two_pos : (0:ℝ)<2)]
    linarith
  filter_upwards [(P.shrink_y ε).eventually hv] with z hz
  have hs := hk.norm_sub_le hz hv.self_of_nhds
  rw [Real.norm_eq_abs,sub_neg_eq_add] at hs
  rw [correction,he,show ∀ a b c : ℝ, a*b/2-0-c/2*a=a*(b-c)/2 by intros;ring,
    abs_div,abs_of_pos (two_pos : (0:ℝ)<2),abs_mul,← P.inner_offset z.2 ε]
  refine le_trans (div_le_div_of_nonneg_right (mul_le_mul (abs_real_inner_le_norm _ _)
    hs (abs_nonneg _) (by positivity)) two_pos.le) ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))
  unfold offset
  ring

lemma linear_estimate {F : V → ℝ} {L : ℝ} {B : V → ℝ}
    (hf : P.LinearBound (fun ε x => (1-ε)*F (P.q+P.y x)) L)
    (hb : ContDiff ℝ ∞ B) (he : ∀ x,P.B x = B (P.y x)) : P.LinearPart F L := by
  obtain ⟨C,hc,hc'⟩ := hf
  obtain ⟨D,hd,hd'⟩ := correction_bound hb he
  refine ⟨max 1 (C+D),le_max_left ..,?_⟩
  filter_upwards [hc',hd'] with ε h₁ h₂
  obtain ⟨c,hc₀,hc₁⟩ := h₁
  obtain ⟨d,hd₀,hd₁⟩ := h₂
  refine ⟨c+d,(abs_add_le ..).trans (le_max_of_le_right (add_le_add hc₀ hd₀)),?_⟩
  filter_upwards [hc₁,hd₁] with z h₁ h₂
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right ..) (sq_nonneg _))
  rw [add_mul (C:ℝ),show ∀ x y a : ℝ, x+y-L-(c+d)*a =
    (x-L-c*a)+(y-0-d*a) by intros;ring]
  exact (abs_add_le ..).trans (add_le_add h₁ h₂)

end Patch
end
end PolarHeat.Face
