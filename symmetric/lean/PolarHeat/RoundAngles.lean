/-
Convert the sum and difference period conditions to the two possible pairs of endpoints.
-/
import PolarHeat.RoundProjection

open Filter Real Module Submodule
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Round
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {x y : UnitVec E} {a b : Pair E} {r : ℝ}

lemma full_turns (x y : ℝ) :
    cos (x+y) = 1 ∧ cos (x-y) = 1 ↔
      (cos x = 1 ∧ cos y = 1) ∨ (cos x = -1 ∧ cos y = -1) := by
  rw [cos_add,cos_sub]
  constructor
  · rintro ⟨h,k⟩
    have he : cos x * cos y = 1 := by linarith
    have hs : sin x * sin y = 0 := by linarith
    rcases mul_eq_zero.mp hs with ht|ht
    · have hh := sin_sq_add_cos_sq x
      rw [ht] at hh
      have ha : cos x ^2 = 1^2 := by linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with hl|hl
      · exact .inl ⟨hl,by rw [hl,one_mul] at he; exact he⟩
      exact .inr ⟨hl,by rw [hl,neg_one_mul] at he;linarith⟩
    have hh := sin_sq_add_cos_sq y
    rw [ht] at hh
    have ha : cos y ^2 = 1^2 := by linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ha with hl|hl
    · exact .inl ⟨by rw [hl,mul_one] at he;exact he,hl⟩
    exact .inr ⟨by rw [hl,mul_neg_one] at he;linarith,hl⟩
  rintro (⟨h,k⟩|⟨h,k⟩) <;>
    have hn : sin x = 0 := by nlinarith [sin_sq_add_cos_sq x]
  · norm_num [hn,h,k]
  norm_num [hn,h,k]

lemma same_iff : y = x ↔ ⟪x.val,y.val⟫ = 1 := by
  constructor
  · rintro rfl
    simp [y.property]
  intro he
  apply Subtype.ext
  rw [← sub_eq_zero,← norm_eq_zero,← sq_eq_zero_iff,norm_sub_sq_real,
    real_inner_comm,he,x.property,y.property]
  norm_num

lemma opposite_iff : y = opposite x ↔ ⟪x.val,y.val⟫ = -1 := by
  rw [same_iff]
  simp [opposite,neg_eq_iff_eq_neg]
end
end PolarHeat.Round
