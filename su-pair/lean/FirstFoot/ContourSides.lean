/-
The phase of the one positive zero, normalized by the sine, strictly decreases with angle.
-/
import FirstFoot.ContourClosed
import FirstFoot.PhaseAtom

open Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open Set MeasureTheory
open scoped Interval

namespace Contour

def offset (t u : ℝ) := atom (π-t) u - (π-t)/2

variable {s t u : ℝ}

theorem supplement (ht : t ∈ Heights) : π-t ∈ Heights := by
  exact ⟨sub_pos.mpr ht.2,sub_lt_self _ ht.1⟩

theorem offset_odd (ht : t ∈ Heights) (u : ℝ) :
    offset t (-u) = -offset t u := by
  unfold offset
  linarith only [Atom.refl (supplement ht) u]

theorem offset_zero (ht : t ∈ Heights) : offset t 0 = 0 := by
  have h := offset_odd ht 0
  rw [neg_zero] at h
  linarith

theorem offset_lt (ht : t ∈ Heights) (u : ℝ) : offset t u < π/2 := by
  have hp : 0 < atom (π-t) (-u) := sub_pos.mpr (arctan_lt_pi_div_two _)
  unfold offset
  linarith only [hp,Atom.refl (supplement ht) u,ht.1]

theorem offset_pos (ht : t ∈ Heights) (h : 0 < offset t u) : 0 < u := by
  by_contra! hu
  have := (Atom.strict (supplement ht)).monotone hu
  have he := offset_zero ht
  unfold offset at *
  linarith only [h,this,he]

theorem offset_deriv (ht : t ∈ Heights) (u : ℝ) :
    HasDerivAt (fun w => offset t w/sin t) (Circle.k (cos (π-t)) u/2) u := by
  have h := ((Atom.deriv (supplement ht) u).sub_const ((π-t)/2)).div_const (sin t)
  refine h.congr_deriv ?_
  rw [sin_pi_sub]
  have hp := sin_pos_of_pos_of_lt_pi ht.1 ht.2
  field_simp

theorem offset_order (hs : s ∈ Heights) (ht : t ∈ Heights) (hst : s < t) (hu : 0 < u) :
    offset t u/sin t < offset s u/sin s := by
  let f (w : ℝ) := offset s w/sin s - offset t w/sin t
  have he : StrictMono f := by
    apply strictMono_of_deriv_pos
    intro w
    have hd := (offset_deriv hs w).fun_sub (offset_deriv ht w)
    change 0 < deriv (fun v => offset s v/sin s - offset t v/sin t) w
    rw [hd.deriv,sub_pos]
    have hp := (Circle.valid_cos (Ioo_subset_Ico_self (supplement hs))).denom w
    have hc := cos_lt_cos_of_nonneg_of_le_pi (supplement ht).1.le
      (supplement hs).2.le (sub_lt_sub_left hst π)
    exact div_lt_div_of_pos_right (one_div_lt_one_div_of_lt hp (by linarith)) (by norm_num)
  have h := he hu
  unfold f at h
  simpa [offset_zero hs,offset_zero ht] using h

/-- One-sided phase costs for the factor with only negative zeros. -/
structure Cost (p : ℝ → ℝ) : Prop where
  positive : ∀ t ∈ Heights, 0 < p t
  order : MonotoneOn (fun t => p t/sin t) Heights

theorem Cost.guard {p b : ℝ → ℝ} (hp : Cost p) (ht : t ∈ Heights)
    (hb : ∀ s ∈ Heights, b s = π/2 - p s + offset s u)
    (h : π/2 ≤ b t) (hs : s ∈ Ioo 0 t) : cos (b s) < 0 := by
  have hs' : s ∈ Heights := ⟨hs.1,hs.2.trans ht.2⟩
  have h1 : p t ≤ offset t u := by linarith only [h,hb t ht]
  have hu := offset_pos ht ((hp.positive _ ht).trans_le h1)
  have h2 := (hp.order hs' ht hs.2.le).trans
    (div_le_div_of_nonneg_right h1 (sin_pos_of_pos_of_lt_pi ht.1 ht.2).le)
  have h3 : p s < offset s u :=
    (div_lt_div_iff_of_pos_right (sin_pos_of_pos_of_lt_pi hs'.1 hs'.2)).mp
      (h2.trans_lt (offset_order hs' ht hs.2 hu))
  rw [hb _ hs']
  exact cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by
    linarith only [offset_lt hs' u,hp.positive _ hs',pi_pos])

theorem Band.sides {J F : ℂ → ℂ} {a : ℝ → ℝ → ℝ} (H : Band J F a) {l r d : ℝ}
    (hl : Cost (fun t => π/2 - a l t + offset t (d-l)))
    (hr : Cost (fun t => a r t - π/2 + offset t (r-d))) :
    Sides F a l r := by
  constructor
  · intro t ht he s hs
    obtain ⟨v,hv,hf,_⟩ := H.left.phase l s ⟨hs.1,hs.2.trans ht.2⟩
    rw [hf]
    exact mul_neg_of_pos_of_neg hv
      (hl.guard (u := d-l) (b := a l) ht (fun _ _ => by ring) he hs)
  intro t ht he s hs
  obtain ⟨v,hv,hf,_⟩ := H.left.phase r s ⟨hs.1,hs.2.trans ht.2⟩
  have hh := hr.guard (u := r-d) (b := fun t => π - a r t) ht
    (fun _ _ => by ring) (by linarith) hs
  rw [cos_pi_sub,neg_lt_zero] at hh
  rw [hf]
  exact mul_pos hv hh

end Contour

end
end HeatKernel.FirstFoot
