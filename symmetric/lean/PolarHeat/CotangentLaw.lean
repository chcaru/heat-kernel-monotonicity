/-
The addition law used to evaluate the cross terms of the B3 transport equation, for both rational and trigonometric logarithms.
-/
import PolarHeat.TripleTaylor

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType.Triple
noncomputable section


variable {x y z C : ℝ} {p : ℝ → ℝ}



def active (x : ℝ) := 0 < |x| ∧ |x| < 1

lemma active.ne (h : active x) : x ≠ 0 := abs_pos.mp h.1

lemma active.neg (h : active x) : active (-x) := by simpa [active] using h

lemma active.sin (h : active x) : Real.sin (π*x) ≠ 0 := by
  have ht := h.2
  have hs := sin_pos_of_pos_of_lt_pi (mul_pos pi_pos h.1) (mul_lt_of_lt_one_right pi_pos ht)
  by_cases he : 0 ≤ x
  · rw [abs_of_nonneg he] at hs
    exact hs.ne'
  rw [abs_of_neg (lt_of_not_ge he),mul_neg,sin_neg] at hs
  exact (neg_pos.mp hs).ne

lemma active.shrink {t : ℝ} (h : active x) (ht : 0 < t) (ht' : t ≤ 1) :
    active (t*x) := by
  simp only [active,abs_mul,abs_of_pos ht]
  exact ⟨mul_pos ht h.1,(mul_le_of_le_one_left (abs_nonneg x) ht').trans_lt h.2⟩

lemma active.near (h : active x) : ∀ᶠ z in 𝓝 x, active z :=
  (continuous_abs.continuousAt (x := x)).eventually (Ioo_mem_nhds h.1 h.2)

def rt (x : ℝ) := 1/x
def ct (x : ℝ) := π*cot (π*x)

structure Law (p : ℝ → ℝ) (C : ℝ) : Prop where
  odd : ∀ x, p (-x) = -p x
  deriv : ∀ {x}, active x → HasDerivAt p (-p x ^ 2-C) x
  add : ∀ {x y}, active x → active y → active (x+y) →
    (p x+p y)*p (x+y)-p x*p y = -C

lemma rational_law : Law rt 0 := by
  constructor
  · simp [rt]
  · intro t ht
    apply ((hasDerivAt_const t (1:ℝ)).div (hasDerivAt_id' t) ht.ne).congr_deriv
    simp [rt,neg_div]
  intro a b ha hb hh
  simp only [rt]
  field_simp [ha.ne,hb.ne,hh.ne]
  ring

lemma trigonometric_law : Law ct (π^2) := by
  constructor
  · simp [ct,cot_eq_cos_div_sin,div_neg]
  · intro t ht
    have h := (hasDerivAt_id' t).const_mul π
    have hs := ht.sin
    unfold ct
    simp only [cot_eq_cos_div_sin]
    apply ((h.cos.div h.sin hs).const_mul π).congr_deriv
    field_simp
    ring
  intro a b ha hb hh
  simp only [ct,cot_eq_cos_div_sin]
  field_simp [ha.sin,hb.sin,hh.sin]
  rw [mul_add π a b,sin_add,cos_add]
  ring
end
end PolarHeat.ClassicalType.Triple
