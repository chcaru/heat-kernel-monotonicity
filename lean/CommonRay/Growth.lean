/-
Pass pointwise divergence on a nonempty open set to divergence of
the integral by truncation. This step requires no uniform asymptotic
near a midpoint, and no restriction on endpoint multiplicities.
-/
import CommonRay.Local

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ}

open MeasureTheory

theorem integral_grows (hn : 0 < n) {F : ℝ → SU n → ℝ}
    (hc : ∀ t, 0 < t → Continuous (F t))
    (hp : ∀ t, 0 < t → ∀ y, 0 ≤ F t y)
    {U : Set (SU n)} (ho : IsOpen U) (hne : U.Nonempty)
    (hlim : ∀ y ∈ U, Tendsto (fun t => F t y) (𝓝[>] 0) atTop) :
    Tendsto (fun t => ∫ y, F t y ∂haar hn) (𝓝[>] 0) atTop := by
  apply tendsto_atTop.2
  intro M
  let d := (haar hn).real U
  have hd : 0 < d := ENNReal.toReal_pos (ho.measure_pos (haar hn) hne).ne' (measure_ne_top _ _)
  let C := (|M|+1)/d
  have hC : 0 < C := by unfold C; positivity
  let G := fun t y => min C (F t y)
  have hG (t : ℝ) (ht : 0 < t) : Continuous (G t) := continuous_const.min (hc t ht)
  have he : Tendsto (fun t => ∫ y in U, G t y ∂haar hn) (𝓝[>] 0)
      (𝓝 (∫ _y in U, C ∂haar hn)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
      (integrable_const _) ?_
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (hG t ht).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact ae_of_all _ (fun y => by
        rw [Real.norm_eq_abs,abs_of_nonneg (le_min hC.le (hp t ht y) : 0 ≤ G t y)]
        exact min_le_left _ _)
    filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(hlim y hy).eventually (eventually_ge_atTop C)] with t ht
    exact (min_eq_left ht).symm
  have hm : M < ∫ _y in U, C ∂haar hn := by
    rw [setIntegral_const,smul_eq_mul,show (haar hn).real U = d from rfl,
      show C = (|M|+1)/d from rfl,mul_div_cancel₀ _ hd.ne']
    linarith [le_abs_self M]
  filter_upwards [self_mem_nhdsWithin,he.eventually (lt_mem_nhds hm)] with t ht h
  have hf := haar_integrable hn (hc t ht)
  refine (h.le.trans (integral_mono (haar_integrable hn (hG t ht)).integrableOn hf.integrableOn
    (fun _ => min_le_right _ _))).trans ?_
  exact setIntegral_le_integral hf (ae_of_all _ (hp t ht))

theorem zoom_pair (c t : ℝ) :
    zoom (c/4) (t/2) * zoom (c/4) (t/2) = zoom c t := by
  rw [zoom,zoom,← exp_add]
  congr 1
  ring

theorem propagate (hn : 0 < n) (a b : SU n) {c : ℝ}
    {U : Set (SU n)} (ho : IsOpen U) (hne : U.Nonempty)
    (hl : ∀ y ∈ U, Tendsto (fun t => zoom (c/4) t * heat t a y) (𝓝[>] 0) atTop)
    (hr : ∀ y ∈ U, Tendsto (fun t => zoom (c/4) t * heat t y b) (𝓝[>] 0) atTop) :
    Tendsto (fun t => zoom c t * heat t a b) (𝓝[>] 0) atTop := by
  let F := fun t y => zoom c t * (heat (t/2) a y * heat (t/2) y b)
  have hh : Tendsto (fun t => ∫ y, F t y ∂haar hn) (𝓝[>] 0) atTop := by
    apply integral_grows hn _ _ ho hne
    · intro y hy
      refine (((hl y hy).atTop_mul_atTop₀ (hr y hy)).comp half_time).congr fun t => ?_
      dsimp only [Function.comp_apply,F]
      rw [mul_mul_mul_comm,zoom_pair]
    · intro t ht
      have hc := density_cont hn (half_pos ht)
      exact continuous_const.mul
        ((hc.comp (continuous_const.mul continuous_id)).mul (hc.comp
          (continuous_inv.mul continuous_const)))
    intro t ht y
    exact (mul_pos (zoom_pos _ _) (mul_pos (heat_pos hn (half_pos ht) _ _)
      (heat_pos hn (half_pos ht) _ _))).le
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  dsimp only [F]
  rw [integral_const_mul,heat_convolution hn (half_pos ht) (half_pos ht),add_halves]

end
end HeatKernel.FirstFoot.CommonRay
