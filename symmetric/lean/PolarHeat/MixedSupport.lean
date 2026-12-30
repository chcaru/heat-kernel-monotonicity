/-
Support description and packet identification for arbitrary mixed-root first bands.
-/
import PolarHeat.MixedIndex

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

variable {A : Packet V} {T U : V ≃ₗᵢ[ℝ] V} {p q : Finset (Fin (n+1))}

namespace Chart
variable (h : Chart r f)
include h

lemma mixed_pos (he : i < j) (hm : magnitude f x = duad i j)
    (hi : ⟪x,f i⟫ = 1) : ∃ u ∈ labels n, x = frequency r f u := by
  have hj : |⟪x,f j⟫| = 1 := by rw [← magnitude,hm];simp [duad,unit,he.ne]
  let b := decide (⟪x,f j⟫ = 1)
  have hb : ⟪x,f j⟫ = if b then 1 else -1 := by
    rcases eq_or_eq_neg_of_abs_eq hj with e|e <;> norm_num [b,e]
  have hu : (i,j,b) ∈ labels n := by simp [labels,he]
  refine ⟨_,hu,h.coordinate_ext fun k => ?_⟩
  rw [h.frequency_entry hu]
  by_cases e : i = k
  · subst k;simp [hi]
  by_cases e' : j = k
  · subst k;simp only [if_neg he.ne,ite_true,hb]
  simp only [if_neg e,if_neg e']
  rw [← abs_eq_zero,← magnitude,hm]
  simp [duad,unit,e,e']

lemma mixed_ordered (he : i < j) (hm : magnitude f x = duad i j) :
    ∃ u ∈ labels n, x = frequency r f u ∨ x = -frequency r f u := by
  have hi : |⟪x,f i⟫| = 1 := by rw [← magnitude,hm];simp [duad,unit,he.ne']
  rcases eq_or_eq_neg_of_abs_eq hi with e|e
  · obtain ⟨u,hu,hx⟩ := h.mixed_pos he hm e
    exact ⟨u,hu,.inl hx⟩
  have hh : magnitude f (-x) = duad i j := by
    rw [← hm];ext1 k;simp [magnitude]
  obtain ⟨u,hu,hx⟩ := h.mixed_pos he hh (by rw [inner_neg_left,e,neg_neg])
  exact ⟨u,hu,.inr (neg_eq_iff_eq_neg.mp hx)⟩

lemma mixed (hm : Middle f x) :
    ∃ u ∈ labels n, x = frequency r f u ∨ x = -frequency r f u := by
  obtain ⟨i,j,he,hx⟩ := hm
  rcases he.lt_or_gt with ht|ht
  · exact h.mixed_ordered ht hx
  rw [duad,add_comm (unit i)] at hx
  exact h.mixed_ordered ht hx

end Chart

end
end PolarHeat.ClassicalType
