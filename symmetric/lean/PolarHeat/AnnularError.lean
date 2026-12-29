/-
Uniform suppression of the localization residual, including the cost of one angular derivative.
-/
import PolarHeat.FlowDerivative

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]


namespace Patch
variable {P : Patch V X} {R : ℝ → C(X,ℝ)} {D : ℝ}

structure Annulus (P : Patch V X) (R : ℝ → C(X,ℝ)) : Prop where
  support : ∃ δ : ℝ, 0 < δ ∧ ∀ r, 0 < r → ∀ x, ‖P.y x‖ < δ → R r x = 0
  estimate : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ x, |R r x| ≤ exp (1/(4*r))

lemma small_interval {f : ℝ → Prop} (h : ∀ᶠ t in 𝓝[>] (0:ℝ), f t) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ u, 0 < u → u ≤ t → f u := by
  obtain ⟨r,hr,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t ht u hu hut
  exact he ⟨hu,hut.trans_lt ht⟩

lemma scale_loss (hb : P.Bounds) {C η : ℝ} (hc : 0 < C) (he : 0 < η) :
    ∀ᶠ u in 𝓝[>] (0:ℝ), C * (1+1/u) * P.normalization u ≤ exp (η/(4*u)) := by
  have hs : Tendsto (fun u : ℝ => 1/u) (𝓝[>] 0) atTop := by
    simpa using tendsto_inv_nhdsGT_zero
  have hv := ((tendsto_exp_div_rpow_atTop 1).comp
    ((tendsto_const_nhds (x := η/8)).pos_mul_atTop (by positivity) hs))
  filter_upwards [hb.scale _ (half_pos he),self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one),
    hv.eventually (eventually_gt_atTop (16*C/η))] with u hu hp h1 ht
  have hp' : 0 < u := hp
  have ht' : 16*C/η < exp (η/8*(1/u))/(η/8*(1/u)) := by simpa using ht
  rw [lt_div_iff₀ (by positivity)] at ht'
  have hm : C*(1+1/u) ≤ exp (η/8*(1/u)) := by
    refine le_trans ?_ ht'.le
    field_simp
    linarith
  refine (mul_le_mul hm hu (P.positive _ hp').le (exp_pos _).le).trans ?_
  rw [← exp_add]
  exact le_of_eq (congrArg _ (by ring))

end Patch
end
end PolarHeat.Face
