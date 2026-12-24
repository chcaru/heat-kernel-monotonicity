/-
One ordinary-ray product determines both ray identities for the scalar heat banks.
-/
import FirstFoot.GaussCoeff

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Gaussian

open Wronskians Laurent Contour Sampling

open RayCount

def Product {n : ℕ} (X : Jets.Path n) (m r σ : ℕ) (y : ℝ) :=
  ∀ t (ht : 0 < t), ∃ b : ℝ, 0 < b ∧
    (coefficients m r σ ht 0).f y = b • ((X.tail ht).law 0).mass

variable {n m r σ τ : ℕ} {t y : ℝ} {X : Jets.Path n}

theorem Product.tilt (h : Product X m r σ y) (ht : 0 < t) (c : ℝ) :
    ∃ b : ℝ, 0 < b ∧ (coefficients m r σ ht c).f y = b • ((X.tail ht).law c).mass := by
  obtain ⟨b,hb,he⟩ := h t ht
  refine ⟨b*radial (X.tail ht) 0 c,mul_pos hb (radial_pos _ _ _),?_⟩
  have hs := law_scale (X.tail ht) 0 c
  rw [sub_zero] at hs
  rw [coefficient_tilt,he,stretch_smul,hs,smul_smul]

theorem Product.rays {X : Jets.Path (m+r)} (h : Product X m r σ y)
    (htau : τ = σ+1 ∨ σ = τ+1) :
    Products X (r*y) (bank m σ y r) (bank m τ y r) := by
  constructor
  · intro t ht
    obtain ⟨b,hb,he⟩ := h t ht
    refine ⟨b,hb,fun x => ?_⟩
    rw [coefficient_value m r σ ht 0,he,value_scale]
    change _ * (_ * (canon (X.tail ht) 0 x).re) = _
    ring
  intro t ht
  obtain ⟨b,hb,he⟩ := h t ht
  have hi : (coefficients m r τ ht 0).f y = -twist ((coefficients m r σ ht 0).f y) := by
    rcases htau with rfl|rfl
    · exact coefficient_flip _ _ _ _ _ _
    · exact coefficient_rev _ _ _ _ _ _
  refine ⟨-b,neg_ne_zero.mpr hb.ne',fun x => ?_⟩
  change (bank m τ y r).eval t x = _
  rw [coefficient_value m r τ ht 0,hi,he,twist_scalar,← neg_smul,value_scale,
    Wronskians.value,series_twist]
  change _ * (_ * (canon (X.tail ht) 0 (pt x π)).re) = _
  ring

theorem Product.opposite (h : Product X m r σ y)
    (htau : τ = σ+1 ∨ σ = τ+1) (ht : 0 < t) (c : ℝ) :
    (coefficients m r τ ht c).f y 0 ≠ 0 ∧
    (coefficients m r τ ht c).normal y 0 = Laurent.base ((X.tail ht).law c) := by
  obtain ⟨b,hb,he⟩ := h.tilt ht c
  have hi : (coefficients m r τ ht c).f y = -twist ((coefficients m r σ ht c).f y) := by
    rcases htau with rfl|rfl
    · exact coefficient_flip _ _ _ _ _ _
    · exact coefficient_rev _ _ _ _ _ _
  have hz : 0 < ((X.tail ht).law c).mass 0 := ((X.tail ht).active c).mass_zero
  simp only [Series.normal,add_zero,hi,he,twist_scalar,← neg_smul,Pi.smul_apply,smul_eq_mul,
    show twist ((X.tail ht).law c).mass 0 = ((X.tail ht).law c).mass 0 by simp [twist]]
  exact ⟨mul_ne_zero (neg_ne_zero.mpr hb.ne') hz.ne',by
    rw [smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ (neg_ne_zero.mpr hb.ne'),mul_one]
    rfl⟩

end Gaussian

end
end HeatKernel.FirstFoot
