/-
Equality in the columnwise triangle argument, by completing squares.
No smoothness of a minimizing segment enters this step.
-/
import Mathlib

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar


variable {ι : Type*} [Fintype ι] {a b c : ι → ℝ} {s t : ℝ}

theorem piecewise_angle {u v w : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hw : 0 ≤ w) (he : w ≤ u+v) :
    w^2 / (s+t) ≤ u^2/s + v^2/t ∧
    (w^2 / (s+t) = u^2/s + v^2/t → u = s/(s+t) * w) := by
  have hst := mul_pos hs ht
  have hh := mul_nonneg hst.le (sub_nonneg.mpr (pow_le_pow_left₀ hw he 2))
  have hn := sq_nonneg (t*u-s*v)
  constructor
  · field_simp
    nlinarith
  intro h
  field_simp at h
  have hz : t*u-s*v = 0 := sq_eq_zero_iff.mp (by nlinarith)
  have hv : w^2 = (u+v)^2 := mul_left_cancel₀ hst.ne' (by nlinarith)
  have e : w = u+v := by nlinarith
  rw [e]
  field_simp
  linarith

theorem column_bound (hs : 0 < s) (ht : 0 < t) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i, c i ≤ a i + b i)
    (ha : ∑ i, a i^2 ≤ 2*s^2) (hb : ∑ i, b i^2 ≤ 2*t^2) :
    (∑ i, c i^2) / (s+t) ≤ 2 * (s+t) := by
  have he := sum_le_sum (s := univ) fun i _ => (piecewise_angle hs ht (hc i) (h i)).1
  rw [sum_add_distrib,← Finset.sum_div,← Finset.sum_div,← Finset.sum_div] at he
  apply he.trans
  rw [mul_add]
  exact add_le_add ((div_le_iff₀ hs).mpr (by nlinarith)) ((div_le_iff₀ ht).mpr (by nlinarith))

theorem column_exact (hs : 0 < s) (ht : 0 < t) (hc : ∀ i, 0 ≤ c i)
    (h : ∀ i, c i ≤ a i + b i)
    (ha : ∑ i, a i^2 ≤ 2*s^2) (hb : ∑ i, b i^2 ≤ 2*t^2) (he : ∑ i, c i^2 = 2*(s+t)^2) :
    (∑ i, a i^2 = 2*s^2) ∧ ∀ i, a i = s/(s+t) * c i := by
  have h1 : ∑ i, c i^2/(s+t) = ∑ i, (a i^2/s + b i^2/t) := by
    refine le_antisymm (sum_le_sum fun i _ => (piecewise_angle hs ht (hc i) (h i)).1) ?_
    rw [sum_add_distrib,← Finset.sum_div,← Finset.sum_div,← Finset.sum_div,he]
    have hp : 2 * (s+t)^2 / (s+t) = 2*s + 2*t := by field_simp
    rw [hp]
    exact add_le_add ((div_le_iff₀ hs).mpr (by nlinarith)) ((div_le_iff₀ ht).mpr (by nlinarith))
  have hh (i : ι) : a i = s/(s+t) * c i :=
    (piecewise_angle hs ht (hc i) (h i)).2
      ((sum_eq_sum_iff_of_le (fun i _ => (piecewise_angle hs ht (hc i) (h i)).1)).mp h1 i (mem_univ _))
  refine ⟨?_,hh⟩
  simp only [hh,mul_pow,← mul_sum,he]
  field_simp
end Polar
end
end HeatKernel.ClassicalGroups
