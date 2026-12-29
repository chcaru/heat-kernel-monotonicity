/-
Perpendicular feet. The active displacement inequalities suffice without any extra reflections.
-/
import PolarHeat.MetricRise

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L H Q : Submodule ℤ V} {G : ℝ → V → ℝ} {x v w z ξ : V}
    {X : Type*} [MetricSpace X] {K : ℝ → X → X → ℝ} {M : LocalFlats X L}


/-- Along the edge the radial half-spaces imply the sign of the
tangential derivative. This property is proved from active periods. -/
def Foot (L : Submodule ℤ V) (x v : V) : Prop :=
  ∀ᶠ s : ℝ in 𝓝 0, ∀ F : StrongDual ℝ V,
    (∀ z, Nearest L (x+s • v) z → F (x+s • v-z) ≤ 0) → s * F v ≤ 0

lemma foot_zero {d : ℝ → ℝ} (hc : ContinuousAt d 0)
    (he : ∀ᶠ s : ℝ in 𝓝 0, s * d s ≤ 0) : d 0 = 0 := by
  rcases lt_trichotomy (d 0) 0 with hn | hn | hp
  · have hf : ∀ᶠ s in 𝓝[<] (0:ℝ), s*d s ≤ 0 ∧ d s < 0 :=
      (he.and (hc.eventually (gt_mem_nhds hn))).filter_mono nhdsWithin_le_nhds
    obtain ⟨s,⟨hle,hs⟩,hlt⟩ := (hf.and self_mem_nhdsWithin).exists
    exact ((mul_pos_of_neg_of_neg hlt hs).not_ge hle).elim
  · exact hn
  have hf : ∀ᶠ s in 𝓝[>] (0:ℝ), s*d s ≤ 0 ∧ 0 < d s :=
    (he.and (hc.eventually (lt_mem_nhds hp))).filter_mono nhdsWithin_le_nhds
  obtain ⟨s,⟨hle,hs⟩,hlt⟩ := (hf.and self_mem_nhdsWithin).exists
  exact ((mul_pos hlt hs).not_ge hle).elim

lemma Foot.zero (h : Foot L x v) (hk : RegularKernel L G) {t : ℝ} (ht : t ∈ good L G) :
    fderiv ℝ (G t) x v = 0 := by
  let d (s : ℝ) := fderiv ℝ (G t) (x+s • v) v
  have hd : Continuous d :=
    (((hk.smooth t ht.1).continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))).clm_apply continuous_const
  have he : ∀ᶠ s in 𝓝 (0:ℝ), s*d s ≤ 0 := by
    filter_upwards [h] with s hs
    exact hs _ fun _ hz => ht.2.normal (hk.periodic _ ht.1)
      ((hk.smooth _ ht.1).differentiable one_ne_zero _).hasFDerivAt hz
  simpa [d] using foot_zero hd.continuousAt he

lemma Foot.finite (h : Foot L x v) (hk : RegularKernel L G)
    (he : ∀ᶠ t in 𝓝[>] (0:ℝ), fderiv ℝ (G t) x v ≠ 0) : (good L G).Finite :=
  hk.test (fun _ ht => h.zero hk ht) he

lemma foot_with {I : Type} (S : Finset I) (a : I → V) (w : I → ℝ)
    (hw : ∀ i ∈ S,0 ≤ w i) (h1 : ∑ i ∈ S, w i ≤ 1)
    (hx : ∑ i ∈ S,w i • a i = x)
    (hm : ∀ᶠ s : ℝ in 𝓝 0, InCell L (x+s • v) ∧ ∀ i ∈ S, Nearest L (x+s • v) (a i)) :
    Foot L x v := by
  filter_upwards [hm] with s hs F hf
  have h₀ := hf _ hs.1
  rw [sub_zero] at h₀
  have he := sum_nonpos fun i hi => mul_nonpos_of_nonneg_of_nonpos (hw i hi) (hf _ (hs.2 i hi))
  have hd := congrArg F hx
  simp only [map_sum,map_smul,smul_eq_mul] at hd
  simp only [map_sub,mul_sub,sum_sub_distrib,← sum_mul,hd] at he
  have ht := mul_le_mul_of_nonpos_right h1 h₀
  rw [map_add,map_smul,smul_eq_mul] at he ht
  linarith
end
end PolarHeat
