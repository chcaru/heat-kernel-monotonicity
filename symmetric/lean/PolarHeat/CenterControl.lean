/-
A bound for the centered differences uniform in the base point.
-/
import PolarHeat.JacobianControl

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}


variable {K : Set V} {f : V → ℝ}

lemma Limited.bound (h : Limited f) (hk : IsCompact K) (v : V) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ K, ‖centered f x v t‖ ≤ C := by
  let u := fun p : V × ℝ => p.1+p.2 • v
  let B := K ×ˢ Set.Icc (-1:ℝ) 1
  have hc : IsCompact (u '' B) := (hk.prod isCompact_Icc).image (by unfold u;fun_prop)
  obtain ⟨C,hC,he⟩ := h.2 _ hc
  refine ⟨C*‖v‖,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with t ht ht₁
  intro x hx
  have ha : 0 < t := ht
  have hb : t < 1 := ht₁
  have hr := he _ ⟨(x,t),⟨hx,by constructor <;> dsimp <;> linarith⟩,rfl⟩ _
    ⟨(x,-t),⟨hx,by constructor <;> dsimp <;> linarith⟩,rfl⟩
  change ‖f (x+t • v) - f (x+(-t) • v)‖ ≤ C * ‖x+t • v - (x+(-t) • v)‖ at hr
  rw [add_sub_add_left_eq_sub,← sub_smul,sub_neg_eq_add,← two_mul,norm_smul,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2*t)] at hr
  rw [centered,norm_div,Real.norm_of_nonneg (by positivity : 0 ≤ 2*t),div_le_iff₀ (by positivity)]
  exact hr.trans_eq (by ring)
end
end PolarHeat.Harmonic
