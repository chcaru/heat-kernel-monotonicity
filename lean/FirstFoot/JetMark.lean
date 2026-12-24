/-
The indexed correction and the product rule for a marked factor.
-/
import FirstFoot.JetAtom

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Jets

open IntegerLaw Laurent Contour RayCount Sampling

def value (X : ℤ → ℝ) (i j : ℤ) := Laurent.coeff X i j + if j = i then side i/2 else 0

def weight (X : ℤ → ℝ) (i j : ℤ) := force (X j-X i)

def Mark (p : Jet) (a : Prop) (u w : ℝ) :=
  (a → p.Root u w) ∧ (¬a → p.Regular u w)

theorem Mark.mul {a b c : Prop} {u v w z : ℝ} {p q : Jet}
    (hp : Mark p a u w) (hq : Mark q b v z) (h : c ↔ a ∨ b) (hd : a → ¬b) :
    Mark (p.mul q) c (u+v) (w+z) := by
  constructor
  · intro hc
    rcases h.mp hc with ha|hb
    · exact (hp.1 ha).mul (hq.2 (hd ha))
    exact (hp.2 fun ha => hd ha hb).mul_root (hq.1 hb)
  intro hc
  exact (hp.2 fun ha => hc (h.mpr (.inl ha))).mul (hq.2 fun hb => hc (h.mpr (.inr hb)))

variable {X g : ℤ → ℝ} {i j : ℤ}

theorem value_sum (h : Field signedBose X (correction g)) (i : ℤ) :
    HasSum (value X i) (g i-1) := by
  have hh := (Laurent.row h i).add (hasSum_ite_eq i (side i/2))
  rw [sub_add_cancel] at hh
  exact hh

theorem geometric {x : ℝ} (hx : 0 < x) :
    -exp x/(1-exp x) = 1+bose x ∧ -exp (-x)/(1-exp (-x)) = -bose x := by
  have hp := exp_pos x
  have hn := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  have hm : 1-exp x ≠ 0 := (sub_neg.mpr (one_lt_exp_iff.mpr hx)).ne
  have hq := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hx))
  unfold bose
  constructor
  · field_simp
    ring
  rw [exp_neg] at hq ⊢
  field_simp

theorem value_right (hs : StrictMono X) (hj : 0 < j) (hn : j ≠ i) :
    value X i j = -exp (X i-X j)/(1-exp (X i-X j)) := by
  rw [value,if_neg hn,add_zero,Laurent.coeff,jump]
  rcases hn.lt_or_gt with he|he
  · have h := sub_pos.mpr (hs he)
    rw [if_pos ⟨hj,he⟩,← neg_sub (X i),signedBose_neg,signedBose_pos h,
      sub_neg_eq_add,(geometric h).1]
  have h := sub_pos.mpr (hs he)
  rw [if_neg (by omega),if_neg (by omega),signedBose_pos h,zero_sub,← (geometric h).2,neg_sub]

theorem value_left (hs : StrictMono X) (hj : j ≤ 0) (hn : j ≠ i) :
    value X i j = -(-exp (X j-X i)/(1-exp (X j-X i))) := by
  rw [value,if_neg hn,add_zero,Laurent.coeff,jump,if_neg (by omega)]
  rcases hn.lt_or_gt with he|he
  · have h := sub_pos.mpr (hs he)
    rw [if_neg (by omega),← neg_sub (X i),signedBose_neg,signedBose_pos h,
      (geometric h).2,zero_sub]
  have h := sub_pos.mpr (hs he)
  rw [if_pos ⟨he,hj⟩,signedBose_pos h,(geometric h).1]
  ring

end Jets

end
end HeatKernel.FirstFoot
