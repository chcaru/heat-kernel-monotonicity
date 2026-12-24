/-
Recover the two zero laws without differentiating an infinite force sum.
-/
import FirstFoot.JetFlow

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Jets

open IntegerLaw Laurent Contour RayCount Sampling

def Simple (P : ℝ → Jet) : Prop :=
  ∀ t, 0 < t → (P t).a = 0 ∧ (P t).b ≠ 0

def Clear (Q : ℝ → Jet) : Prop := ∀ t, 0 < t → (Q t).a ≠ 0

variable {P Q : ℝ → Jet} {v : ℝ → ℝ} {σ u r t f : ℝ}

namespace Flow

theorem speed (h : Flow σ P Q v) (hp : Simple P) (hq : Clear Q)
    (ht : 0 < t) (hr : (P t).Root u f) (hb : (Q t).b = r*(Q t).a) :
    v t = 2*σ*(u-r) := by
  obtain ⟨k,l,hk,_,he⟩ := h t ht
  exact he.speed hr (hp t ht).2 hb (hq t ht) (hk.zero (v := v) ht fun s hs => (hp s hs).1)

theorem rate_eq (h : Flow σ P Q v) (hp : Simple P) (hq : Clear Q)
    (ht : 0 < t) : v t = rate σ (P t) (Q t) := by
  obtain ⟨k,l,hk,_,he⟩ := h t ht
  have h0 := he.zero
  rw [(hp t ht).1,hk.zero (v := v) ht fun s hs => (hp s hs).1] at h0
  have ha := (hp t ht).2
  have hb := hq t ht
  unfold rate
  field_simp
  linear_combination -h0

theorem accel (h : Flow σ P Q v) (hs : σ^2 = 1) (hp : Simple P) (hq : Clear Q)
    (ht : 0 < t) (hr : (P t).Root u f) : HasDerivAt v f t := by
  obtain ⟨k,l,hk,hl,he⟩ := h t ht
  have ha := hq t ht
  have hb := (div_mul_cancel₀ (Q t).b ha).symm
  have hd := he.accel hs hr (hp t ht).2 hb ha hk hl
    (hk.zero (v := v) ht fun s ls => (hp s ls).1)
  exact hd.congr_of_eventuallyEq ((eventually_gt_nhds ht).mono fun _ ls => h.rate_eq hp hq ls)

end Flow

end Jets

end
end HeatKernel.FirstFoot
