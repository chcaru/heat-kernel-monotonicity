/-
The curvature obstruction for a simple facet, including a zero
curvature component. The off-cut inputs and the spectral input
are spelled out separately.
-/
import PolarHeat.TwoLifts

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

open PDE

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {K : ℝ → V → ℝ}
    {S : ℝ → ℝ} {x v c z : V}

structure TwoSheets (R : ι → Factor V) (S : ℝ → ℝ) (K : ℝ → V → ℝ) (z : V) : Prop where
  expansion : ∃ a b e : ℝ → V → ℝ,
    OffCut R S a 0 (mid z) ∧ OffCut R S b z (mid z) ∧
    (∀ t, 0 < t → ContDiff ℝ 2 (e t)) ∧
    (∀ t, 0 < t → K t = fun x => a t x + b t x + e t x) ∧
    ∀ v, Tendsto (fun t => 2*t * (S t * second (e t) (mid z) v z)) (𝓝[>] 0) (𝓝 0)

theorem TwoSheets.limit (h : TwoSheets R S K z)
    (hr : CentralValues R z) (hv : ⟪v,z⟫ = 0) :
    Tendsto (fun t => 2*t * (S t * second (K t) (mid z) v z)) (𝓝[>] 0)
      (𝓝 (-‖z‖ ^ 2 * amp R (mid z) * ⟪curvature R z,v⟫)) := by
  obtain ⟨a,b,e,ha,hb,hc,he,hl⟩ := h.expansion
  have ht := ((ha.midpoint hr hv).add (hb.opposite hr hv)).add (hl v)
  convert! ht.congr' _ using 2
  · ring
  filter_upwards [self_mem_nhdsWithin] with t hp
  rw [he t hp, second_add ((ha.smooth t hp).add (hb.smooth t hp)) (hc t hp),
    second_add (ha.smooth t hp) (hb.smooth t hp)]
  ring

structure TwiceRegular (L : Submodule ℤ V) (K : ℝ → V → ℝ) : Prop where
  periodic : ∀ t, 0 < t → Periodic L (K t)
  smooth : ∀ t, 0 < t → ContDiff ℝ 2 (K t)
  mixed : ∀ x v w : V, ∃ (σ : Type) (D : HeatSeries σ),
    ∀ t, 0 < t → second (K t) x v w = D.value t

variable {L H : Submodule ℤ V} [DiscreteTopology L]

theorem Outside.midpoint_obstruction (h : Outside L H z)
    (hk : TwiceRegular L K) (hs : TwoSheets R S K z)
    (hr : CentralValues R z) (hv : ⟪v,z⟫ = 0) (ho : ⟪curvature R z,v⟫ ≠ 0) :
    (good L K).Finite := by
  obtain ⟨σ,D,hD⟩ := hk.mixed (mid z) v z
  have hn : -‖z‖ ^ 2 * amp R (mid z) * ⟪curvature R z,v⟫ ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr
      (pow_ne_zero _ (norm_ne_zero_iff.mpr h.nonzero))) (exp_pos _).ne') ho
  refine (D.finite_zeros ?_).subset ?_
  · filter_upwards [(hs.limit hr hv).eventually_ne hn, self_mem_nhdsWithin] with t ht hp
    intro he
    rw [hD t hp, he, mul_zero, mul_zero] at ht
    exact ht rfl
  intro t ht
  exact ⟨ht.1, (hD t ht.1).symm.trans
    (facet_hessian h.midpoint hv (hk.smooth t ht.1) (hk.periodic t ht.1) ht.2)⟩

theorem Outside.midpoint_equal (h : Outside L H z) (hk : TwiceRegular L K)
    (hs : TwoSheets R S K z) (hr : CentralValues R z) (hi : (good L K).Infinite)
    {a b : V} {r s : ℝ} (ha : ⟪a,z⟫ ≠ 0) (hb : ⟪b,z⟫ ≠ 0)
    (hra : ⟪curvature R z,a⟫ = r * ⟪a,z⟫)
    (hsb : ⟪curvature R z,b⟫ = s * ⟪b,z⟫) : r = s := by
  by_contra e
  let v := ⟪b,z⟫ • a - ⟪a,z⟫ • b
  have hv : ⟪v,z⟫ = 0 := by
    rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]; ring
  refine hi (h.midpoint_obstruction hk hs hr hv ?_)
  rw [inner_sub_right, real_inner_smul_right, real_inner_smul_right, hra, hsb]
  convert! mul_ne_zero (mul_ne_zero ha hb) (sub_ne_zero.mpr e) using 1
  ring
end
end PolarHeat
