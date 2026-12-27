/-
The two boundary integrals dominate the folded counts for every
regular angle. This also justifies the change of integration domain
at each new parameter.
-/
import FirstFoot.BoundaryNormal
import FirstFoot.CircleFold

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

open MeasureTheory Set
open scoped Interval

open Circle

namespace Count

variable {p q a c T : ℝ} {n : ℕ} {X : ℤ → ℝ}

theorem dominated (hp : -1 ≤ p) (hp' : p ≤ 1) (hq : Valid q)
    (hi : Integrable (fun t => kernelPair p a t * count X 1 c t)) :
    Integrable (fun t => k q t * count X 1 c t) := by
  have hm : Measurable (k q) := by unfold k; fun_prop
  have hq0 : 0 < 1+q := by linarith only [hq.1]
  have hc := cosh_pos a
  apply ((hi.const_mul (2*cosh a)).const_mul (2/(1+q))).mono
    (hm.mul (measurable X 1 c)).aestronglyMeasurable
  have hne : ∀ᵐ t : ℝ, t ≠ -a := by
    rw [ae_iff]
    simp
  filter_upwards [hne] with t ht
  have ht0 := singular_denom (x := t+a) (by intro he; apply ht; linarith)
  have hb : k 1 (t+a) ≤ k p (t+a) := by
    exact one_div_le_one_div_of_le (by linarith) (by linarith)
  have hd : 0 ≤ k p (t-a) := one_div_nonneg.mpr (by linarith only [hp,one_le_cosh (t-a)])
  have he : k 1 t ≤ 2*cosh a*k 1 (t+a) := by
    have h := upper_line a (t+a)
    rw [add_sub_cancel_right] at h
    linarith only [h,at_one.pos (t+a+a)]
  have hf : k q t ≤ 2/(1+q)*(2*cosh a*kernelPair p a t) := by
    refine (hq.bound t).trans (mul_le_mul_of_nonneg_left (he.trans ?_) (by positivity))
    exact mul_le_mul_of_nonneg_left (hb.trans (le_add_of_nonneg_right hd)) (by positivity)
  simp only [Pi.mul_apply,Real.norm_eq_abs,abs_mul,abs_of_pos (hq.pos t),abs_of_nonneg
    (kernelPair_nonneg hp a t),abs_of_pos (show 0 < 2*cosh a by positivity),
    abs_of_pos (show 0 < 2/(1+q) by positivity)]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hf (abs_nonneg (count X 1 c t))

theorem fold_regular (ht : 0 < T) (hr : OrderedLift n T X)
    (hp : -1 ≤ p) (hp' : p ≤ 1) (hq : Valid q)
    (hi : Integrable (fun t => kernelPair p a t * count X 1 c t)) :
    IntegrableOn (fun t => K T q t*count X 1 c t) (Set.Ioc 0 T) ∧
    2*(∫ t in Set.Ioc 0 T, K T q t*count X 1 c t) = ∫ t, k q t*count X 1 c t :=
  fold ht hr (k_neg q) (dominated hp hp' hq hi)

end Count

/-- The phase relative to one monomial, expressed through its boundary count. -/
def centeredPhase (X : ℤ → ℝ) (c θ : ℝ) :=
  sin θ/4*(∫ t, k (cos θ) t * count X 1 c t)

end
end HeatKernel.FirstFoot
