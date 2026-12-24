/-
Absolute convergence of both fields follows from the odds tails.
-/
import FirstFoot.JetRoot

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Jets

open IntegerLaw Laurent Contour RayCount Sampling

def drift (X : ℤ → ℝ) (i : ℤ) := (i:ℝ)+1/2 - ∑' j, signedBose (X j-X i)
def pull (X : ℤ → ℝ) (i : ℤ) := ∑' j, force (X j-X i)

variable {X : ℤ → ℝ}

theorem interaction_sum (h : Tails X) {K : ℝ → ℝ} (hi : Interaction K)
    (hp : ∀ {x}, 0 < x → 0 < K x)
    (hd : ∀ {x y}, 0 < x → x ≤ y → exp (y-x)*K y ≤ K x) (i : ℤ) :
    Summable fun j => K (X j-X i) := by
  obtain ⟨δ,hδ,hs⟩ := Sampling.separate h (X i)
  have hz : K 0 = 0 := by
    have e := hi.odd 0
    rw [neg_zero] at e
    linarith
  refine Summable.of_norm_bounded
    ((cloud_sum h (X i)).summable.mul_left (exp δ * K δ)) fun j => ?_
  rw [Real.norm_eq_abs,fall]
  by_cases he : X i = X j
  · rw [he,sub_self,hz,abs_zero]
    exact mul_nonneg (mul_pos (exp_pos _) (hp hδ)).le (exp_pos _).le
  have ht := hs j he
  have hab : |K (X j-X i)| = K |X i-X j| := by
    rcases lt_or_gt_of_ne he with hj|hj
    · rw [abs_of_neg (sub_neg.mpr hj),neg_sub,abs_of_pos (hp (sub_pos.mpr hj))]
    rw [abs_of_pos (sub_pos.mpr hj),← neg_sub (X i),hi.odd,abs_neg,
      abs_of_pos (hp (sub_pos.mpr hj))]
  rw [hab,mul_right_comm,← exp_add,← sub_eq_add_neg,← neg_sub _ δ,exp_neg,inv_mul_eq_div]
  exact (le_div_iff₀ (exp_pos _)).mpr (by rw [mul_comm]; exact hd hδ ht)

theorem signed_decay {x y : ℝ} (hx : 0 < x) (hy : x ≤ y) :
    exp (y-x)*signedBose y ≤ signedBose x := by
  have hy' := hx.trans_le hy
  rw [signedBose_pos hx,signedBose_pos hy',bose,bose,exp_sub]
  have h1 := sub_pos.mpr (one_lt_exp_iff.mpr hx)
  have h2 := sub_pos.mpr (one_lt_exp_iff.mpr hy')
  field_simp
  linarith only [exp_le_exp.mpr hy]

theorem field (h : Tails X) : Field signedBose X (correction (drift X)) := by
  intro i
  have hs := interaction_sum h boseInteraction
    (fun {x} hx => by rw [signedBose_pos hx]; exact bose_pos hx) signed_decay i
  rw [correction,drift,sub_sub_cancel]
  exact hs.hasSum

theorem force_sum (h : Tails X) : ForceLaw X (pull X) :=
  fun i => (interaction_sum h forceInteraction force_pos force_exp_decay i).hasSum

end Jets

end
end HeatKernel.FirstFoot
