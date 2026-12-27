/-
An ordered period of vanishing samples forces the complete canonical product.
-/
import FirstFoot.ZeroRelabel

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace ThetaRows

open Gaussian Wronskians RayCount Laurent Contour Sampling

variable {X : ℤ → ℝ} {n : ℕ} {T : ℝ} {F G R : ℂ → ℂ} {a b : ℂ}

theorem scale_quotient (hf : Multiplier F n T a) (hg : Multiplier G n T b)
    (hb : b ≠ 0) (hn : ∀ x : ℝ, G x ≠ 0) (hd : Differentiable ℂ R)
    (he : ∀ z, R z * G z = F z) : Scales R (2*T) (a/b) := by
  let p : ℂ := ↑(2*T:ℝ)
  suffices h : (fun z => R (z+p)) = (fun z => a/b*R z) from fun z => congrFun h z
  apply real_identity (by fun_prop) (by fun_prop)
  intro x
  apply mul_right_cancel₀ (show G ((x:ℂ)+p) ≠ 0 by rw [← Complex.ofReal_add]; exact hn _)
  unfold p
  rw [he,hf _,hg _,← he x]
  field_simp

theorem factor (hr : OrderedLift n T X) (ht : 0 < T) (hd : Differentiable ℂ F)
    (hp : Rolls F) (hm : Multiplier F n T a)
    (hz : ∀ i, F (pt (X i) π) = 0) (hn : ∃ z, F z ≠ 0) :
    ∃ U : ℤ → ℝ, ∃ h : OrderedLift n T U, F 0 ≠ 0 ∧
      ∀ z, F z = F 0 * canon (h.summable_odds ht) 0 z := by
  let hx := hr.summable_odds ht
  obtain ⟨R,hR,hpR,he⟩ := divide_product hx hr.strict 0 hd hp hz
  obtain ⟨d,hd',hg⟩ := canon_multiplier hx hr 0
  have hq := scale_quotient hm hg (Complex.ofReal_ne_zero.mpr hd'.ne')
    (fun x => by rw [canon_real]; exact Complex.ofReal_ne_zero.mpr (radial_pos _ _ _).ne') hR he
  obtain ⟨z,hz'⟩ := hn
  have hnR : R z ≠ 0 := by
    intro h
    exact hz' (by rw [← he,h,zero_mul])
  obtain ⟨k,hk⟩ := monomial (by positivity) hq hR hpR ⟨z,hnR⟩
  have h0 : F 0 = R 0 := by
    have hc := canon_real hx 0 0
    rw [Complex.ofReal_zero,radial_self,Complex.ofReal_one] at hc
    rw [← he,hc,mul_one]
  have h1 : F 0 ≠ 0 := by intro h; rw [hk z,← h0,h,zero_mul] at hnR; exact hnR rfl
  refine ⟨_,relabel_row hr k,h1,fun w => ?_⟩
  rw [relabel_canon hx k,← he w,hk w,← h0,mul_assoc]

end ThetaRows

end
end HeatKernel.FirstFoot
