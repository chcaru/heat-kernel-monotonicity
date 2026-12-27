/-
Subcritical growth on just two translates per period removes all other Laurent modes.
-/
import FirstFoot.SampleLines
import FirstFoot.SampleNormalize

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Sampling

open IntegerLaw Laurent Contour RayCount

variable {X U : ℤ → ℝ} {n : ℕ} {c T : ℝ} {F Q : ℂ → ℂ}

def Growth (hx : Tails X) (T c : ℝ) (F : ℂ → ℂ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ L : ℝ, ∀ (j : ℤ) (y : ℝ), (y = firstLine X ∨ y = lastLine X) →
    ∀ x, x = y+j*(2*T) → L ≤ |x| → ∀ t,
      ‖F (pt x t)‖ ≤ ε * exp |x| * radial hx c x

theorem choose_end (ht : 0 < T) (k : ℤ) (hk : k ≠ 0) (hk' : k ≠ -1)
    (X : ℤ → ℝ) (L c : ℝ) :
    ∃ j : ℤ, ∀ y, y = firstLine X ∨ y = lastLine X →
      ∀ x, x = y+j*(2*T) → L ≤ |x| ∧
        (0 ≤ x ∧ c ≤ x ∧ (1:ℝ) ≤ k ∨ x ≤ 0 ∧ x ≤ c ∧ (k:ℝ) ≤ -2) := by
  have hp : 0 < 2*T := by positivity
  let w := max (firstLine X) (lastLine X)
  let v := min (firstLine X) (lastLine X)
  have hv (y) (hy : y = firstLine X ∨ y = lastLine X) : v ≤ y ∧ y ≤ w := by
    rcases hy with rfl|rfl
    · exact ⟨min_le_left _ _,le_max_left _ _⟩
    exact ⟨min_le_right _ _,le_max_right _ _⟩
  rcases lt_or_ge k 0 with h|h
  · obtain ⟨l,hl⟩ := exists_int_gt ((|L|+|c|+w)/(2*T))
    have hu := (div_lt_iff₀ hp).mp hl
    refine ⟨-l,fun y hy x he => ?_⟩
    rw [Int.cast_neg] at he
    have hb : x ≤ -(|L|+|c|) := by linarith only [hu,he,(hv y hy).2]
    refine ⟨?_,Or.inr ⟨?_,?_,?_⟩⟩
    · linarith only [hb,neg_le_abs x,le_abs_self L,abs_nonneg c]
    · linarith only [hb,abs_nonneg L,abs_nonneg c]
    · linarith only [hb,abs_nonneg L,neg_le_abs c]
    exact_mod_cast (show k ≤ -2 by omega)
  obtain ⟨l,hl⟩ := exists_int_gt ((|L|+|c|-v)/(2*T))
  have hu := (div_lt_iff₀ hp).mp hl
  refine ⟨l,fun y hy x he => ?_⟩
  have hb : |L|+|c| ≤ x := by linarith only [hu,he,(hv y hy).1]
  refine ⟨?_,Or.inl ⟨?_,?_,?_⟩⟩
  · linarith only [hb,le_abs_self x,le_abs_self L,abs_nonneg c]
  · linarith only [hb,abs_nonneg L,abs_nonneg c]
  · linarith only [hb,abs_nonneg L,le_abs_self c]
  exact_mod_cast (show 1 ≤ k by omega)

theorem mode_compare (hx : Tails X) (hu : Tails U) (hg : Gaps X U) {x k : ℝ}
    (hb : 0 ≤ x ∧ c ≤ x ∧ 1 ≤ k ∨ x ≤ 0 ∧ x ≤ c ∧ k ≤ -2) :
    min 1 (exp (-c)) * exp (-k*x) * exp |x| * radial hx c x ≤ radial hu c x := by
  rw [mul_assoc _ (exp _) (exp _),← exp_add]
  rcases hb with ⟨hp,hl,hk⟩|⟨hp,hl,hk⟩
  · rw [abs_of_nonneg hp]
    refine le_trans (mul_le_of_le_one_left (radial_pos hx _ _).le ?_) (right_radial hx hu hg hl)
    refine mul_le_one₀ (min_le_left _ _) (exp_pos _).le (exp_le_one_iff.mpr ?_)
    nlinarith only [hk,hp]
  rw [abs_of_nonpos hp]
  refine le_trans (mul_le_mul_of_nonneg_right ?_ (radial_pos hx _ _).le) (left_radial hx hu hg hl)
  refine le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (exp_pos _).le) ?_
  rw [← exp_add,exp_le_exp]
  nlinarith only [hk,hp]

end Sampling

end
end HeatKernel.FirstFoot
