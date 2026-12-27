/-
A local comparison for a weighted derivative at a maximum. Subtract
a scalar multiple of the reference solution before differentiating.
Only a first derivative of the logarithmic slope survives.
-/
import MatrixHeat.Minimum

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

variable {F f a w z : ℝ → ℝ} {x b : ℝ}

theorem curvature (hm : IsLocalMax f x) (hf : ContDiffAt ℝ 2 f x) :
    deriv (deriv f) x ≤ 0 := by
  by_contra! ha
  have hd : ContDiffAt ℝ 1 (deriv f) x := hf.derivWithin (by norm_num)
  have he := Parabolic.rise (hd.differentiableAt (by simp)).hasDerivAt ha
  obtain ⟨c,hc,hg⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨d,hd',hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((hf.eventually (by simp)).filter_mono nhdsWithin_le_nhds)
  obtain ⟨y,hy,hl⟩ := ((show ∀ᶠ y in 𝓝[>] x, y ∈ Set.Ioo x (min c d)
    from Ioo_mem_nhdsGT (lt_min hc hd')).and
    (show ∀ᶠ y in 𝓝[>] x, f y ≤ f x from hm.filter_mono nhdsWithin_le_nhds)).exists
  have hf' (r) (hr : r ∈ Set.Icc x y) : DifferentiableAt ℝ f r := by
    rcases hr.1.eq_or_lt with hx|hx
    · subst r; exact hf.differentiableAt (by norm_num)
    exact (show ContDiffAt ℝ 2 f r from hh
      ⟨hx,hr.2.trans_lt (lt_min_iff.mp hy.2).2⟩).differentiableAt (by norm_num)
  obtain ⟨r,hr,he'⟩ := exists_hasDerivAt_eq_slope f (deriv f) hy.1
    (fun u hu => (hf' u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hf' u (Set.Ioo_subset_Icc_self hu)).hasDerivAt)
  have hr' : deriv f x < deriv f r := hg ⟨hr.1,hr.2.trans (lt_min_iff.mp hy.2).1⟩
  rw [hm.deriv_eq_zero,he',lt_div_iff₀ (sub_pos.mpr hy.1),zero_mul,sub_pos] at hr'
  exact hl.not_gt hr'

theorem subtract_product (hm : IsLocalMax F x)
    (he : F =ᶠ[𝓝 x] fun y => z y - a y * w y)
    (hz : ContDiffAt ℝ 2 z x) (ha : ContDiffAt ℝ 2 a x)
    (hw : ContDiffAt ℝ 2 w x) (h0 : w x = 0) (hd : HasDerivAt a b x) :
    deriv (deriv z) x - a x * deriv (deriv w) x ≤ 2*b*deriv w x := by
  let f := fun y => z y - a y * w y
  have hm' : IsLocalMax f x := by
    change ∀ᶠ y in 𝓝 x, f y ≤ f x
    filter_upwards [hm,he] with y hy hey
    exact (le_of_eq hey.symm).trans (hy.trans (le_of_eq he.eq_of_nhds))
  have hd' {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g x) :
      HasDerivAt (deriv g) (deriv (deriv g) x) x :=
    ((show ContDiffAt ℝ 1 (deriv g) x from hg.derivWithin (by norm_num)).differentiableAt
      (by simp)).hasDerivAt
  have hk := curvature hm' (hz.sub (ha.mul hw))
  have eq : deriv f =ᶠ[𝓝 x] fun y => deriv z y -
      (deriv a y * w y + a y * deriv w y) := by
    filter_upwards [hz.eventually (by simp),ha.eventually (by simp),hw.eventually (by simp)]
      with y hz' ha' hw'
    exact ((hz'.differentiableAt (by norm_num)).hasDerivAt.fun_sub
      ((ha'.differentiableAt (by norm_num)).hasDerivAt.fun_mul
        (hw'.differentiableAt (by norm_num)).hasDerivAt)).deriv
  rw [eq.deriv_eq,((hd' hz).fun_sub
    (((hd' ha).fun_mul (hw.differentiableAt (by norm_num)).hasDerivAt).fun_add
      (hd.fun_mul (hd' hw)))).deriv,h0,hd.deriv] at hk
  linarith

end
end HeatKernel.FirstFoot.SmallRanks
