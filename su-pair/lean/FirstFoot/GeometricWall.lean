/-
Extend the radial identity through the repeated eigenvalues by
continuity and the explicit separating perturbation.
-/
import FirstFoot.GeometricRadial

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

theorem regular_slide (hu : ∑ i, u i = 0) :
    ∀ᶠ s in 𝓝[≠] (0:ℝ), Regular (Weyl.slide u s) := by
  have hh := (shifted_limit u (staircase n)).eventually (eventually_ne_nhds (denominator_ne hu))
  filter_upwards [hh,self_mem_nhdsWithin] with s hs h
  have hz : s ≠ 0 := h
  apply regular_of_ne
  rw [Weyl.delta,slide_det]
  exact mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hz)) hs

theorem regular_extension (b : Fin n) {f g : Vec n → ℂ} (hf : Continuous f) (hg : Continuous g)
    (he : ∀ x, Regular (chart b x) → f x = g x) (x : Vec n) : f x = g x := by
  let u := chart b x
  let Y := fun s => x + (Weyl.slide u s - u)
  have hy : Tendsto Y (𝓝[≠] (0:ℝ)) (𝓝 x) := by
    have ha := (tendsto_const_nhds (x := x)).add
      ((slide_limit u).sub (tendsto_const_nhds (x := u)))
    simpa only [sub_self,add_zero] using! ha
  refine tendsto_nhds_unique_of_eventuallyEq ((hf.tendsto _).comp hy) ((hg.tendsto _).comp hy) ?_
  filter_upwards [regular_slide (chart_sum b x)] with s hs
  apply he
  have hz : ∑ i, (Weyl.slide u s - u) i = 0 := by
    rw [show (∑ i, (Weyl.slide u s - u) i) = (∑ i, Weyl.slide u s i) - ∑ i, u i from
        sum_sub_distrib _ _,slide_sum (by have := b.isLt; omega) (chart_sum b x)]
    exact (sub_eq_zero.mpr (chart_sum b x).symm)
  have hd := chart_line b (Weyl.slide u s - u) x 1
  rw [one_smul,one_smul,chart_fixed b hz,add_comm (Weyl.slide u s - u) x] at hd
  change Regular (chart b (x + (Weyl.slide u s - u)))
  rw [hd,add_comm,sub_add_cancel]
  exact hs

theorem radial_identity (b : Fin n) {K : SU n → ℝ} {F : Mat n → ℂ} (hF : Extension K F)
    (x : Vec n) :
    radial (fun y => angular b F y * den b y) x =
      laplace b F (point (chart b x)) * den b x := by
  exact regular_extension b (radial_cont ((angular_smooth b hF.smooth).mul (den_smooth b)))
    (((laplace_cont b hF.smooth).comp (point_cont.comp (chart_cont b))).mul
      (den_smooth b).continuous) (radial_identity_regular b hF) x

end
end HeatKernel.FirstFoot.Geometric
