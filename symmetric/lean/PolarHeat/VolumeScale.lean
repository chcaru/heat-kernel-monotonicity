/-
Constant rescaling of the heat kernel when probability and Riemannian volumes differ.
-/
import PolarHeat.SpectralConsequences

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def HeatSeries.mult {ι : Type} (D : HeatSeries ι) (c : ℝ) : HeatSeries ι where
  rate := D.rate
  coeff i := c * D.coeff i
  finite := D.finite
  nonneg := D.nonneg
  summable _ ht := ((D.summable _ ht).mul_left c).congr fun _ => (mul_assoc ..).symm

lemma HeatSeries.mult_value {ι : Type} (D : HeatSeries ι) (c t : ℝ) :
    (D.mult c).value t = c * D.value t := by
  simp only [HeatSeries.value,HeatSeries.mult,mul_assoc,tsum_mul_left]

variable {L : Submodule ℤ V} {G U : ℝ → V → ℝ} {c : ℝ}

lemma RegularKernel.multiply (h : RegularKernel L G)
    (he : ∀ t, 0 < t → U t = fun x => c * G t x) : RegularKernel L U := by
  constructor
  · intro t ht x z hz
    simp only [he _ ht,h.periodic _ ht _ _ hz]
  · intro t ht
    rw [he _ ht]
    exact contDiff_const.mul (h.smooth _ ht)
  intro x v
  obtain ⟨ι,D,hd⟩ := h.expansion x v
  refine ⟨ι,D.mult c,fun t ht => ?_⟩
  rw [he _ ht,fderiv_const_mul ((h.smooth _ ht).differentiable one_ne_zero _),
    _root_.smul_apply,smul_eq_mul,hd _ ht,HeatSeries.mult_value]

lemma TwiceRegular.multiply (h : TwiceRegular L G)
    (he : ∀ t, 0 < t → U t = fun x => c * G t x) : TwiceRegular L U := by
  constructor
  · intro t ht x z hz
    simp only [he _ ht,h.periodic _ ht _ _ hz]
  · intro t ht
    rw [he _ ht]
    exact contDiff_const.mul (h.smooth _ ht)
  intro x v w
  obtain ⟨ι,D,hd⟩ := h.mixed x v w
  refine ⟨ι,D.mult c,fun t ht => ?_⟩
  rw [he _ ht,second_mul (f := fun _ => c) contDiff_const (h.smooth _ ht),hd _ ht,
    HeatSeries.mult_value]
  simp [second]

lemma times_positive_scale {X : Type*} [MetricSpace X] {K U : ℝ → X → X → ℝ}
    (he : ∀ t, 0 < t → ∃ c : ℝ, 0 < c ∧ ∀ x y, U t x y = c * K t x y) :
    timesOf U = timesOf K := by
  ext t
  apply and_congr_right
  intro ht
  obtain ⟨c,hc,he'⟩ := he t ht
  constructor
  · intro h γ hg a ha b hb hle
    apply le_of_mul_le_mul_left _ hc
    rw [← he',← he']
    exact h γ hg ha hb hle
  intro h γ hg a ha b hb hle
  simp only [he']
  exact mul_le_mul_of_nonneg_left (h γ hg ha hb hle) hc.le
end
end PolarHeat
