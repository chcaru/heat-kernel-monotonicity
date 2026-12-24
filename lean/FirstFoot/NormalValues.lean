/-
Both normal derivatives in one calculation. The only array-specific
part is the elementary evaluation at the two endpoints. On the upper
boundary the endpoint sum gives tilted means, and on the lower one
it gives the logarithmic correction field.
-/
import FirstFoot.PhasePrimitive
import FirstFoot.CountIntegral

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open MeasureTheory Set
open scoped Interval

open Circle

def tiltTerm (X : ℤ → ℝ) (z : ℝ) (i : ℤ) :=
  (1-h 1 (X i-z))/2 - (if i ≤ 0 then 1 else 0)

/-- The mean at a tilt z from the individual linear factors of the
canonical product. The subtracted bits implement the monomial cutoff. -/
def TiltMean (X : ℤ → ℝ) (z M : ℝ) := HasSum (tiltTerm X z) (M-1)

namespace Count

variable {X : ℤ → ℝ} {c a p L : ℝ}

def endValue (X : ℤ → ℝ) (c a p : ℝ) (i : ℤ) :=
  -p*(h p (X i-(c-a))+h p (X i-(c+a)))

theorem line_eval (hp : p^2 = 1) (hp' : -1 ≤ p)
    (hseg : ∀ i, X i-c ≠ c-X (1-i) → ∀ t ∈ [[X i-c,c-X (1-i)]],
      0 < cosh (t+a)+p ∧ 0 < cosh (t-a)+p)
    {b : ℤ → ℝ} (hs : HasSum b L)
    (he : ∀ i : ℤ, endValue X c a p i + endValue X c a p (1-i) = 2*(b i+b (1-i))) :
    Integrable (fun t => kernelPair p a t*count X 1 c t) ∧
      (∫ t, kernelPair p a t*count X 1 c t) = 4*L := by
  have hi (i : ℤ) :
      IntervalIntegrable (kernelPair p a) volume (X i-c) (c-X (1-i)) ∧
      (∫ t in (X i-c)..(c-X (1-i)), kernelPair p a t) =
        primitive p a (c-X (1-i))-primitive p a (X i-c) := by
    by_cases h : X i-c = c-X (1-i)
    · rw [h]
      simp
    exact eval_pair hp (hseg i h)
  refine integral (kernelPair_nonneg hp' a) (fun i => (hi i).1) ?_
  have ht := (hs.add ((reverseLabel 1).hasSum_iff.mpr hs)).mul_left 2
  rw [show 2*(L+L) = 4*L by ring] at ht
  refine ht.congr_fun fun i => ?_
  change (∫ t in (X i-c)..(c-X (1-i)), kernelPair p a t) = 2*(b i+b (1-i))
  rw [(hi i).2,← he,← neg_sub (X (1-i)) c,primitive_odd]
  unfold primitive endValue
  simp only [show ∀ x : ℝ, x-c+a = x-(c-a) by intro x; ring,
    show ∀ x : ℝ, x-c-a = x-(c+a) by intro x; ring]
  ring

theorem tilt_eval {M N : ℝ} (h1 : TiltMean X (c-a) M) (h2 : TiltMean X (c+a) N) :
    Integrable (fun t => kernelPair 1 a t*count X 1 c t) ∧
      (∫ t, kernelPair 1 a t*count X 1 c t) = 4*((M-1)+(N-1)) := by
  refine line_eval (by norm_num) (by norm_num)
    (fun _ _ _ _ => ⟨at_one.denom _,at_one.denom _⟩)
    (HasSum.add h1 h2) ?_
  intro i
  unfold tiltTerm endValue
  split_ifs <;> first | omega | ring

theorem signed_end (hs : StrictMono X) {i j : ℤ} :
    h (-1) (X i-X j) = 2*signedBose (X i-X j) +
      (if j < i then 1 else if i < j then -1 else 0) := by
  simp only [h_signed, sub_pos, sub_neg, hs.lt_iff_lt]

theorem shifted_end (hs : StrictMono X) (h0 : c-a = X 0) (h1 : c+a = X 1)
    (i : ℤ) : endValue X c a (-1) i + endValue X c a (-1) (1-i) =
      2*(signedBose (X i-X 0)+signedBose (X i-X 1) +
        (signedBose (X (1-i)-X 0)+signedBose (X (1-i)-X 1))) := by
  unfold endValue
  rw [h0,h1,signed_end hs,signed_end hs,signed_end hs,signed_end hs]
  rcases lt_trichotomy i 0 with h|h|h
  · simp only [if_pos (show i < 0 by omega),if_pos (show i < 1 by omega),
      if_neg (show ¬0 < i by omega),if_neg (show ¬1 < i by omega),
      if_pos (show 0 < 1-i by omega),if_pos (show 1 < 1-i by omega)]
    ring
  · subst i
    norm_num
    ring
  rcases (show (1:ℤ) ≤ i by omega).eq_or_lt with h'|h'
  · subst i
    norm_num
    ring
  simp only [if_pos h,if_pos h',if_neg (show ¬0 < 1-i by omega),if_neg (show ¬1 < 1-i by omega),
    if_pos (show 1-i < 0 by omega),if_pos (show 1-i < 1 by omega)]
  ring

end Count

end
end HeatKernel.FirstFoot
