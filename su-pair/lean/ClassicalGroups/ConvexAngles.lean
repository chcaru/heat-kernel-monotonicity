/-
The squared spherical angle is strictly convex in the real part of a
unit scalar product. We include the equality case with zero weights.
-/
import Mathlib

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar


theorem sine_tangent {a : ℝ} (h : a ∈ Set.Ioo 0 π) : 0 < sin a - a * cos a := by
  let f := fun s : ℝ => sin s - s * cos s
  have hh : StrictMonoOn f (Set.Icc 0 π) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (by unfold f; fun_prop)
    intro t ht
    rw [interior_Icc] at ht
    have hd : HasDerivAt f (t * sin t) t := by
      apply ((hasDerivAt_sin t).sub ((hasDerivAt_id' t).mul (hasDerivAt_cos t))).congr_deriv
      ring
    rw [hd.deriv]
    exact mul_pos ht.1 (sin_pos_of_mem_Ioo ht)
  simpa [f] using hh ⟨le_rfl,pi_pos.le⟩ (Set.Ioo_subset_Icc_self h) h.1

theorem ratio_strict : StrictMonoOn (fun s => s / sin s) (Set.Ioo 0 π) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo ..)
    (continuousOn_id.div continuous_sin.continuousOn fun _ h => (sin_pos_of_mem_Ioo h).ne')
  intro x hx
  rw [isOpen_Ioo.interior_eq] at hx
  have hn := sin_pos_of_mem_Ioo hx
  have h := ((hasDerivAt_id' x).div (hasDerivAt_sin x) hn.ne').deriv
  simp only [one_mul] at h
  exact lt_of_lt_of_eq (div_pos (sine_tangent hx) (sq_pos_of_pos hn)) h.symm

theorem angle_convex : StrictConvexOn ℝ (Set.Icc (-1:ℝ) 1) (fun x => arccos x ^ 2) := by
  refine StrictMonoOn.strictConvexOn_of_deriv (convex_Icc ..) (by fun_prop) ?_
  rw [interior_Icc]
  have hd (x) (hx : x ∈ Set.Ioo (-1:ℝ) 1) :
      deriv (fun u => arccos u ^ 2) x = -2 * (arccos x / sin (arccos x)) := by
    change deriv (arccos ^ 2) x = _
    rw [((hasDerivAt_arccos hx.1.ne' hx.2.ne).pow 2).deriv,sin_arccos]
    norm_num
    ring
  intro x hx y hy h
  rw [hd _ hx,hd _ hy]
  exact mul_lt_mul_of_neg_left (ratio_strict
    ⟨arccos_pos.mpr hy.2,arccos_lt_pi.mpr hy.1⟩ ⟨arccos_pos.mpr hx.2,arccos_lt_pi.mpr hx.1⟩
    (strictAntiOn_arccos (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hy) h)) (by norm_num)

variable {ι : Type*} [Fintype ι] {p w : ι → ℝ}

theorem jensen_angle (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hp : ∀ i, p i ∈ Set.Icc (-1:ℝ) 1) :
    arccos (∑ i, w i * p i)^2 ≤ ∑ i, w i * arccos (p i)^2 :=
  angle_convex.convexOn.map_sum_le (fun i _ => hw i) hs (fun i _ => hp i)

theorem jensen_exact (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
    (hp : ∀ i, p i ∈ Set.Icc (-1:ℝ) 1)
    (h : arccos (∑ i, w i * p i)^2 = ∑ i, w i * arccos (p i)^2)
    (j : ι) (hj : 0 < w j) : p j = ∑ i, w i * p i := by
  let S := univ.filter fun i => 0 < w i
  have he (g : ι → ℝ) : ∑ i ∈ S, w i * g i = ∑ i, w i * g i :=
    sum_filter_of_ne fun i _ hv => (hw i).lt_of_ne (Ne.symm (left_ne_zero_of_mul hv))
  have hS : ∑ i ∈ S, w i = 1 := by simpa [hs] using he (fun _ => 1)
  have hh := angle_convex.map_sum_eq_iff (w := w) (p := p)
    (fun i hi => (mem_filter.mp hi).2) hS (fun i _ => hp i)
  simp only [smul_eq_mul] at hh
  unfold S at he
  rw [he p,he (fun i => arccos (p i) ^ 2)] at hh
  exact hh.mp h j (mem_filter.mpr ⟨mem_univ _,hj⟩)
end Polar
end
end HeatKernel.ClassicalGroups
