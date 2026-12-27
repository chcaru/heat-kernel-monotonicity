/-
A single comparison at label zero transfers the strict sign.
-/
import FirstFoot.SineSign
import FirstFoot.Likelihood

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

variable {u s w : IntegerLaw}

theorem restricted_le (h : Below s.mass w.mass) (u : IntegerLaw) :
    s.mass 0 * u.restricted w ≤ w.mass 0 * u.restricted s := by
  refine hasSum_le ?_ ((u.restricted_sum w).mul_left _) ((u.restricted_sum s).mul_left _)
  intro i
  rcases lt_trichotomy i 0 with hi|hi|hi
  · have hl : u.labelMass i ≤ 0 := mul_nonpos_of_nonpos_of_nonneg
      (Int.cast_nonpos.mpr hi.le) (u.positive i)
    have hc := mul_le_mul_of_nonpos_right (h _ _ (neg_pos.mpr hi)) hl
    linarith only [hc]
  · simp [hi,labelMass]
  have hl : 0 ≤ u.labelMass i := mul_nonneg (by exact_mod_cast hi.le) (u.positive i)
  have hc := mul_le_mul_of_nonneg_right (h _ _ (neg_neg_of_pos hi)) hl
  linarith only [hc]

theorem sign_transfer (h : Below s.mass w.mass) (h0 : 0 < w.mass 0) (he : s.Symmetric)
    (hu : ∀ θ ∈ Set.Ioo 0 π, u.oddPart θ < 0)
    (hs : ∀ θ ∈ Set.Ioo 0 π, 0 < s.labelSine θ) : u.restricted w < 0 :=
  neg_of_mul_neg_right ((restricted_le h u).trans_lt
    (mul_neg_of_pos_of_neg h0 (u.sign_symmetric s he hu hs))) (s.positive _)

end IntegerLaw

end
end HeatKernel.FirstFoot
