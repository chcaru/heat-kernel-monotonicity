/-
A finite bilateral product with the simple zero marked by its label.
-/
import FirstFoot.JetMark

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Jets

open IntegerLaw Laurent Contour RayCount Sampling

variable {X : ℤ → ℝ} {i j : ℤ}

theorem right (hs : StrictMono X) (hj : 0 < j) :
    Mark (alternating (bern (exp_pos (X i-X j)))) (j = i) (value X i j) (weight X i j) := by
  rw [forward]
  constructor
  · rintro rfl
    simpa [weight,value,coeff_self,side,hj.not_ge] using atom_root
  intro hn
  rw [value_right hs hj hn,weight,← neg_sub (X i)]
  exact atom_regular (sub_ne_zero.mpr (hs.injective.ne (Ne.symm hn)))

theorem left (hs : StrictMono X) (hj : j ≤ 0) :
    Mark (alternating (bern (exp_pos (X j-X i))).flip) (j = i) (value X i j) (weight X i j) := by
  rw [backward]
  constructor
  · rintro rfl
    simpa [weight,value,coeff_self,side,hj,neg_div] using reflect_root atom_root
  intro hn
  rw [value_left hs hj hn,weight]
  simpa only [force_neg,neg_neg] using
    reflect_regular (atom_regular (sub_ne_zero.mpr (hs.injective.ne hn)))

def chunk (f : ℤ → ℝ) (n : ℕ) := f (n+1) + f (-(n:ℤ))
def window (f : ℤ → ℝ) (n : ℕ) := ∑ j ∈ range n, chunk f j

theorem pair_mark (hs : StrictMono X) (i : ℤ) (n : ℕ) :
    Mark (alternating (pair X (X i) n)) ((n:ℤ)+1 = i ∨ -(n:ℤ) = i)
      (chunk (value X i) n) (chunk (weight X i) n) := by
  unfold pair chunk
  rw [alternating_plus (bounded_rapid (bit_range _)) (bounded_rapid (flip_range _))]
  exact (right (i := i) hs (show 0 < (n:ℤ)+1 by omega)).mul
    (left hs (show -(n:ℤ) ≤ 0 by omega)) Iff.rfl (by omega)

theorem finite (hs : StrictMono X) (i : ℤ) (n : ℕ) :
    Mark (alternating (trunc X (X i) n)) (-(n:ℤ) < i ∧ i ≤ n)
      (window (value X i) n) (window (weight X i) n) := by
  induction n with
  | zero =>
    simp only [trunc,partialLaw,origin,window,range_zero,sum_empty]
    exact ⟨by omega, fun _ => Jet.exponential_regular _ _⟩
  | succ n ih =>
    rw [show trunc X (X i) (n+1) = (trunc X (X i) n).plus (pair X (X i) n) from rfl,
      alternating_plus (bounded_rapid (trunc_range _ _ _)) (bounded_rapid (pair_range _ _ _)),
      window,window,sum_range_succ,sum_range_succ]
    exact ih.mul (pair_mark hs i n) (by omega) (by omega)

theorem trunc_root (hs : StrictMono X) (i : ℤ) :
    ∀ᶠ n in atTop, (alternating (trunc X (X i) n)).Root
      (window (value X i) n) (window (weight X i) n) := by
  filter_upwards [eventually_ge_atTop (i.natAbs+1)] with n hn
  exact (finite hs i n).1 (by omega)

end Jets

end
end HeatKernel.FirstFoot
