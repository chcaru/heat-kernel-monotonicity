/-
A left-hand quadratic comparison at the wall recovers the
intrinsic acceleration of the smooth matrix kernel.
-/
import FootCurvature.Wall

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.FootCurvature
noncomputable section

open Turns Weyl MatrixHeat

open CommonRay Geometric Wronskians

variable {d : ℕ} {t T y r : ℝ}

theorem stationary (d : ℕ) (ht : 0 < t) (hy : 0 < y) (hu : y < 1)
    (hp : y = projection d) : slope d t y 1 = 0 := by
  rw [at_end d ht hy hu,hp,sub_self,zero_mul]

theorem lane_expansion (d : ℕ) (ht : 0 < t) (hy : 0 < y) (hu : y < 1)
    (hp : y = projection d) :
    Quadratic (fun h => lane d t y (1+h)) 0 (bend d t y 1) := by
  have hd (h : ℝ) : HasDerivAt (fun x => lane d t y (1+x)) (slope d t y (1+h)) h := by
    simpa only [Function.comp_def,mul_one] using
      (first d ht y (1+h)).comp h ((hasDerivAt_id' h).const_add 1)
  have hh : HasDerivAt (fun x => slope d t y (1+x)) (bend d t y 1) 0 := by
    simpa only [Function.comp_def,mul_one,add_zero] using
      (second d ht y (1+0)).comp 0 ((hasDerivAt_id' (0:ℝ)).const_add 1)
  simpa only [add_zero,stationary d ht hy hu hp] using Quadratic.of_deriv hd hh

theorem remove_offset (d : ℕ) : Radial.displacement d (projection d) = 0 := by
  rw [Radial.displacement,projection,Nat.cast_succ,sub_self]

theorem wall_identity (ht : 0 < t) (hT : 0 < π^2/t) {C : ℝ}
    (h : Agreement d hT (lane d t) C 0) (hy : 0 < y) (hu : y < 1) :
    (lane d t y 1 * Radial.denominator d y 0 = C * Radial.weighted d hT y 0) ∧
    (fun x => lane d t y (1+x) * Radial.denominator d y x) =ᶠ[𝓝[<] (0:ℝ)]
      (fun x => C * Radial.weighted d hT y x) := by
  have hn : Radial.denominator d y 0 ≠ 0 := by
    rw [Radial.denominator_zero]
    exact pow_ne_zero _ (Mixed.sine hy hu).ne'
  constructor
  · rw [endpoint_value ht hT h hy hu,← Radial.displaced_zero d hT,Radial.displaced,
      mul_assoc,div_mul_cancel₀ _ hn]
  have hc := (Radial.denominator_rate d hy hu : HasDerivAt _ _ _).continuousAt
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (-1:ℝ) < 0),
    (hc.eventually_ne hn).filter_mono nhdsWithin_le_nhds] with x hx hx'
  rw [h y _ hy hu (by linarith [hx.1]) (by linarith [hx.2]),add_zero,Radial.onRay,
    add_sub_cancel_left,Radial.displaced,mul_assoc,div_mul_cancel₀ _ hx']

theorem bend_exact (ht : 0 < t) (hy : 0 < y) (hu : y < 1) (hp : y = projection d)
    {v : ℝ} (hv : Quadratic (Radial.denominator d y) 0 v) :
    bend d t y 1 / lane d t y 1 = rate d y (π^2/t) - v / Radial.denominator d y 0 := by
  have hT : 0 < π^2/t := by positivity
  obtain ⟨C,_,hc⟩ := density_agrees d ht hT
  have hm := (lane_expansion d ht hy hu hp).mul hv
  have hp' := hp.symm ▸ remove_offset d
  have hw := (weighted_expansion d hT hy hu hp').scale C
  obtain ⟨he,he'⟩ := wall_identity ht hT hc hy hu
  simp only [add_zero,mul_zero,zero_mul] at hm hw
  have hh := hm.unique_left hw (by simpa using he) he'
  rw [← mul_assoc C,← he] at hh
  have hn : Radial.denominator d y 0 ≠ 0 := by
    rw [Radial.denominator_zero]
    exact pow_ne_zero _ (Mixed.sine hy hu).ne'
  have hj : lane d t y 1 ≠ 0 := (density_pos (by omega) ht _).ne'
  field_simp
  linarith only [hh]

end
end HeatKernel.FirstFoot.FootCurvature
