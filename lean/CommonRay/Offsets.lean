/-
Constant shifts and positive rescalings preserve the result.
Remove the long-time subtraction for a finite measure, or replace
it by 1 at all times if the mass near zero is finite.
-/
import CommonRay.Positive

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Geometric

variable {n : ℕ}

open MeasureTheory MetricHeat
variable {d : ℕ} {B : Fin d → Mat n} {ν : Measure ℝ}

theorem Increases.affine {h : Axes B} {f g : SU n → ℝ} {A c : ℝ}
    (hf : Increases h f) (ha : 0 < A) (he : ∀ x, x ≠ 1 → g x = A*f x + c) :
    Increases h g := by
  letI := h.space.toPseudoMetricSpace
  obtain ⟨X,hX,hT,hL,hm,hp,b,hb,hs⟩ := hf
  let R := √(cost X)
  refine ⟨X,hX,hT,hL,hm,hp,b,hb,fun a => ?_⟩
  obtain ⟨h0,hg,hd,hk,_⟩ := hs a
  let γ := arc a X hX
  refine ⟨h0,hg,hd,?_⟩
  suffices hh : ∀ r ∈ Set.Icc b R, 0 < deriv (fun s => g (a⁻¹ * γ s)) r from ⟨hh,mono hh⟩
  intro r hr
  have hc : Continuous γ := continuous_const.mul ((ray_cont hX).comp
    (continuous_id.div_const R))
  have hne : γ r ≠ a := by
    intro eq
    have hh := hd 0 r le_rfl (hb.1.le.trans hr.1) hr.2
    change dist (γ 0) (γ r) = _ at hh
    rw [show γ 0 = a from h0,eq,dist_self,sub_zero] at hh
    exact (hb.1.trans_le hr.1).ne hh
  have ht := ((differentiableAt_of_deriv_ne_zero (hk r hr).ne').hasDerivAt.const_mul A).add_const c
  have he' : (fun s => g (a⁻¹ * γ s)) =ᶠ[𝓝 r] fun s => A * f (a⁻¹ * γ s) + c := by
    filter_upwards [hc.continuousAt.eventually_ne hne] with s hs'
    exact he _ (fun h' => hs' (inv_mul_eq_one.mp h').symm)
  rw [(ht.congr_of_eventuallyEq he').deriv]
  exact mul_pos ha (hk r hr)

theorem weight_measurable (n k : ℕ) : Measurable (weight n k) := by
  unfold weight fast
  apply Measurable.ite measurableSet_Ici <;> fun_prop

theorem weight_unit (n : ℕ) (t : ℝ) :
    0 ≤ weight n 0 t ∧ |1 - offset 1 t| ≤ weight n 0 t := by
  rw [weight,offset]
  split
  · simpa [fast] using (exp_pos (-t * gap n)).le
  simp

theorem center_int (hν : Integrable (weight n 0) ν) : Integrable (fun t => 1 - offset 1 t) ν :=
  hν.mono' (measurable_const.sub (offset_measurable _)).aestronglyMeasurable
    (ae_of_all _ (fun t => by rw [Real.norm_eq_abs]; exact (weight_unit n t).2))

theorem centered (hn : 2 ≤ n) (hν : Admissible n ν) (hi : Integrable (weight n 0) ν)
    {g : SU n} (hg : g ≠ 1) :
    Integrable (fun t => density t g - 1) ν ∧
    (∫ t, density t g - 1 ∂ν) = mixture ν g - ∫ t, 1 - offset 1 t ∂ν := by
  have h₁ := mixture_integrable hn hν hg
  have h₂ := center_int hi
  have hh : (fun t => density t g - 1) = fun t =>
      (density t g - offset 1 t) - (1 - offset 1 t) := funext fun _ => by ring
  rw [hh,integral_sub h₁ h₂]
  exact ⟨h₁.sub h₂,rfl⟩

theorem finite_admissible (hn : 2 ≤ n) [IsFiniteMeasure ν] (hne : ν ≠ 0)
    (hν : ∀ᵐ t ∂ν, 0 < t) :
    Admissible n ν ∧ Integrable (weight n 0) ν := by
  suffices hi : Integrable (weight n 0) ν from ⟨Admissible.of_moment hne hν ⟨0,hi⟩,hi⟩
  refine (integrable_const (μ := ν) (1:ℝ)).mono' (weight_measurable _ _).aestronglyMeasurable ?_
  filter_upwards [hν] with t ht
  rw [Real.norm_eq_abs,abs_of_nonneg (weight_unit n t).1,weight]
  split
  · exact exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht.le)
      (gap_pos hn).le)
  exact (pow_zero t).le

theorem finite_mixture (hn : 4 ≤ n) (h : Axes B) [IsFiniteMeasure ν] (hne : ν ≠ 0)
    (hν : ∀ᵐ t ∂ν, 0 < t) :
    (∀ g : SU n, g ≠ 1 → Integrable (fun t => density t g) ν) ∧
    Increases h (fun g : SU n => ∫ t, density t g ∂ν) := by
  obtain ⟨ha,hi⟩ := finite_admissible (show 2 ≤ n by omega) hne hν
  have he (g : SU n) (hg : g ≠ 1) := centered (by omega) ha hi hg
  have hh (g : SU n) (hg : g ≠ 1) : Integrable (fun t => density t g) ν := by
    simpa only [sub_add_cancel] using ((he g hg).1.fun_add (integrable_const (1:ℝ)))
  refine ⟨hh,(positive hn h ha).affine (c := (∫ _t, (1:ℝ) ∂ν) - ∫ t, 1 - offset 1 t ∂ν)
    zero_lt_one (fun x hx => ?_)⟩
  have hz := (he x hx).2
  rw [integral_sub (hh x hx) (integrable_const _)] at hz
  linarith

end
end HeatKernel.FirstFoot.CommonRay
