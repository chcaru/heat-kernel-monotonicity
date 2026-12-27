/-
At a spatial minimum, the group Laplacian has nonnegative real part.
A minimum at the right end of a time interval allows a left derivative.
-/
import MatrixHeat.Compact
import MatrixHeat.Linearity
import FirstFoot.ParaCalc

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Geometric

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem re_deriv {F : ℝ → ℂ} {a : ℂ} (hd : HasDerivAt F a t) :
    HasDerivAt (fun r => (F r).re) a.re t :=
  Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd

theorem time_min {f : ℝ → ℝ} {a : ℝ} (hd : HasDerivAt f a t)
    (ht : 0 < t) (h : ∀ r ∈ Set.Icc 0 t, f t ≤ f r) : a ≤ 0 := by
  by_contra! ha
  have hh := hd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)
  obtain ⟨y,hy,he⟩ := ((show ∀ᶠ y in 𝓝[<] t, y ∈ Set.Ioo 0 t from Ioo_mem_nhdsLT ht).and
    (hh.eventually (lt_mem_nhds ha))).exists
  rw [slope_def_field,lt_div_iff_of_neg (sub_neg.mpr hy.2),zero_mul,sub_neg] at he
  exact (h y ⟨hy.1.le,hy.2.le⟩).not_gt he

theorem curve_min {F : ℝ → ℂ} (hf : ContDiff ℝ 2 F)
    (h : ∀ s, (F 0).re ≤ (F s).re) : 0 ≤ (iteratedDeriv 2 F 0).re := by
  have h1 := hf.differentiable (by norm_num)
  have hd : ContDiff ℝ 1 (deriv F) := ContDiff.deriv' (hf.of_le (by norm_num))
  have h2 := hd.differentiable_one
  have hm : IsLocalMax (fun s => -(F s).re) 0 :=
    Filter.Eventually.of_forall fun s => neg_le_neg (h s)
  have hc := Parabolic.curvature hm (fun s => (re_deriv (h1 s).hasDerivAt).neg)
    (re_deriv (h2 0).hasDerivAt).neg
  rw [iteratedDeriv_succ,iteratedDeriv_one]
  exact neg_nonpos.mp hc.2

theorem laplace_min (b : Fin n) {G : Mat n → ℂ} (hg : ContDiff ℝ 2 G)
    (g : SU n) (h : ∀ y : SU n, (G g.val).re ≤ (G y.val).re) :
    0 ≤ (laplace b G g.val).re := by
  rw [(canonical_frame b).laplace b hg,Complex.re_sum]
  apply sum_nonneg
  intro i _
  apply curve_min (hg.comp (trajectory_smooth g.val (canonical n i)))
  intro s
  rw [Function.comp_apply,trajectory_zero]
  exact h (g * ray _ ((canonical_frame b).tangent i).path s)

end
end HeatKernel.FirstFoot.MatrixHeat
