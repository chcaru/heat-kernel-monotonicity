/-
The noncancelling singular-face test uses only the off-cut limit of the logarithmic gradient.
-/
import PolarHeat.SingularReduction

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

variable {P : Patch V X} {t u r ε τ a b A L : ℝ}

namespace Patch


variable {g : ℝ → ℝ}

lemma inner_offset (P : Patch V X) (x : X) (ε : ℝ) :
    ⟪P.offset ε x,P.d⟫ = ⟪P.y x,P.d⟫ := by
  rw [offset,inner_add_left,real_inner_smul_left,P.perp,mul_zero,add_zero]

lemma shrink_correction [CompactSpace X] (P : Patch V X) (ε : ℝ) :
    Tendsto (fun z : ℝ × X => P.correction z.2) (P.center ε) (𝓝 0) := by
  obtain ⟨B,hB⟩ := compact_bound P.B.continuous
  have hm : Tendsto (fun z : ℝ × X => ‖P.offset ε z.2‖*‖P.d‖*B/2) (P.center ε) (𝓝 0) := by
    simpa using! ((((P.shrink_offset ε).norm.mul_const ‖P.d‖).mul_const B).div_const 2)
  apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
  refine squeeze_zero (fun _ => abs_nonneg _) (fun z => ?_) hm
  change |P.correction z.2| ≤ _
  rw [correction,abs_div,abs_of_pos (two_pos : (0:ℝ)<2),abs_mul,← P.inner_offset z.2 ε]
  exact div_le_div_of_nonneg_right (mul_le_mul (abs_real_inner_le_norm _ _) (by
    simpa using hB z.2) (abs_nonneg _) (by positivity)) two_pos.le

def First (P : Patch V X) (H : ℝ) :=
  ∀ᶠ ε in 𝓝[>] (0:ℝ), Tendsto (fun z => (1-ε)*⟪P.d,P.logGrad ε z⟫)
    (P.center ε) (𝓝 H)

theorem Control.first [CompactSpace X] {H : ℝ} (h : P.Control) (hg : P.Observable L g)
    (hx : P.First H) (hn : H ≠ L) : ∀ᶠ t in 𝓝[>] (0:ℝ), g t ≠ 0 := by
  refine h.extract (A := 1) (a := fun _ => H-L) (τ := fun _ => 1) hg tendsto_const_nhds
    (sub_ne_zero.mpr hn) ?_ ?_
  · filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t ht
    exact ⟨ht.le,le_rfl⟩
  filter_upwards [hx,self_mem_nhdsWithin] with ε he hp
  refine ⟨0,by norm_num,?_⟩
  have ht : Tendsto (P.signal ε) (P.center ε) (𝓝 H) := by
    simpa only [signal,add_zero] using! he.add (P.shrink_correction ε)
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _ (show 0 < ε from hp))] with z hz
  rw [Real.dist_eq] at hz
  rw [one_mul,add_sub_cancel,zero_mul,sub_zero,one_mul,mul_one]
  exact hz.le.trans (le_add_of_nonneg_right (sq_nonneg _))

end Patch
end
end PolarHeat.Face
