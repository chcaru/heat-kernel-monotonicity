/-
Remove the pi-squared enclosure by affine interpolation after differentiation.
-/
import ClassicalGroups.WeightedGradient

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.CentralCheck
noncomputable section

open ShortTime

variable {m n i j k w q r : ℕ} {t T : ℝ}

variable {f : ℝ → ℝ} {a b z y : ℝ}

def drift' (n x : ℝ) := (n^2-1)/2 - 2*(1-1/n)*x
def evaluated (n u x v w r : ℝ) :=
  n*(drift n u x*v + x^2*w) -
    (x-n)*(drift' n x*v + (drift n u x+2*x)*w + x^2*r)

theorem has_score (n u : ℝ) (h : DifferentiableAt ℝ f T)
    (hh : DifferentiableAt ℝ (deriv f) T) :
    HasDerivAt (score n u f) (drift' n T * f T +
      (drift n u T+2*T)*deriv f T + T^2*deriv (deriv f) T) T := by
  have H : HasDerivAt (drift n u) (drift' n T) T := by
    have he := ((((hasDerivAt_id' T).const_mul ((n^2-1)/2)).sub_const
      (n*(n^2-1)*u/12)).sub (((hasDerivAt_id' T).pow 2).const_mul (1-1/n)))
    convert he using 1 <;> first | rfl | (simp [drift'];ring)
  have he := (H.mul h.hasDerivAt).add (((hasDerivAt_id' T).pow 2).mul hh.hasDerivAt)
  convert he using 1 <;> first | rfl | (simp;ring)

theorem check_eq (n u : ℝ) (h : DifferentiableAt ℝ f T)
    (hh : DifferentiableAt ℝ (deriv f) T) :
    check n u f T = evaluated n u T (f T) (deriv f T) (deriv (deriv f) T) := by
  rw [check,shape,(has_score n u h hh).deriv,score,evaluated]

theorem linear_floor {F : ℝ → ℝ} (h : ∃ A B, ∀ x, F x = A+B*x)
    (ha : a ≤ z) (hb : z ≤ b) (ha' : y ≤ F a) (hb' : y ≤ F b) : y ≤ F z := by
  obtain ⟨A,B,h⟩ := h
  rw [h] at ha' hb' ⊢
  rcases le_total 0 B with hp|hp
  · exact ha'.trans (by gcongr)
  exact hb'.trans (add_le_add le_rfl (mul_le_mul_of_nonpos_left hb hp))

theorem interpolate (n : ℝ) (h : DifferentiableAt ℝ f T)
    (hh : DifferentiableAt ℝ (deriv f) T)
    (ha : a ≤ z) (hb : z ≤ b)
    (ha' : y ≤ check n a f T) (hb' : y ≤ check n b f T) : y ≤ check n z f T := by
  refine linear_floor (F:=fun x => check n x f T) ?_ ha hb ha' hb'
  refine ⟨check n 0 f T, -(n*(n^2-1)/12)*(n*f T-(T-n)*deriv f T),fun x => ?_⟩
  simp only [check_eq n _ h hh,evaluated,drift]
  ring

theorem finite_bound {Q : ℤ} {cs : Rows}
    (hw : 0 < weight m 0) (hf : fair (m+1) Q = true)
    (ha : signTest m (weight m 0) Q cs = true) (ht : (m:ℝ)+1 ≤ T) :
    1/2 ≤ check (m+1) (π^2) (estimate m 0 cs) T := by
  have he (L : ℤ) (h : certify (m+1) Q (signRows m (weight m 0) L cs) = true) :
      1/2 ≤ check (m+1) ((L:ℝ)/digits) (estimate m 0 cs) T := by
    have hp : Price ((m:ℤ)+1) Q := by simpa using price_valid hf
    have hh := certified hp (T:=T) (by push_cast;exact ht) h
    change 0 ≤ series _ T at hh
    rw [check_rows _ _ _ _ hw] at hh
    have hk : 0 < (weight m 0:ℝ) * (pref (m+1):ℝ) := by unfold pref digits;positivity
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hh hk)
  rw [signTest,Bool.and_eq_true] at ha
  obtain ⟨h1,h2⟩ := estimated_diff m 0 cs
  exact interpolate _ (h1 T) (h2 T) pi_enclosure.1 pi_enclosure.2
    (he _ ha.1) (by simpa using he _ ha.2)
end
end HeatKernel.FirstFoot.CentralCheck
