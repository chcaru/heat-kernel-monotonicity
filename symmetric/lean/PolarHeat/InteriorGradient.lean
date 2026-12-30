/-
Separate the first spatial derivative through order two and identify the leading slope.
-/
import PolarHeat.UniqueCoefficient

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Geometry Module
open scoped ContDiff

variable {G F : ℝ → V → ℝ} {b : ℕ} {n m : ℝ}
    {f g : V → ℝ}

namespace InteriorAt
variable (a : InteriorAt R x G)

lemma split_gradient (ht : 0 < t) (y v : V) :
    fderiv ℝ (a.package.profile t) y v = fderiv ℝ (a.F 0) y v +
      t * fderiv ℝ a.poly.linear y v + t^2 * fderiv ℝ (a.remainder t) y v := by
  have h₁ := a.smooth_zero.differentiable (by simp) y
  have h₂ := a.poly.first.differentiable (by simp) y
  have h₃ := (a.continuous_remainder ht).differentiable (by norm_num) y
  rw [funext (a.decompose ht),fderiv_fun_add (h₁.fun_add (h₂.const_mul t)) (h₃.const_mul (t^2)),
    fderiv_fun_add h₁ (h₂.const_mul t)]
  simp only [_root_.add_apply,fixed_mul (differentiableAt_const _) h₂,
    fixed_mul (differentiableAt_const _) h₃]
  simp

lemma ray_limit :
    Tendsto (fun t => (a.package.profile t x - a.F 0 x) / t)
      (𝓝[>] (0:ℝ)) (𝓝 (a.poly.linear x)) := by
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := (ht.mul (a.tail_value.comp (atStart_fix x))).const_add (a.poly.linear x)
  rw [zero_mul,add_zero] at h
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hh : 0 < t := ht'
  rw [a.decompose hh]
  simp only [id,Function.comp_apply,Function.uncurry]
  field_simp
  ring

lemma base_gradient (hx : Generic R x) (v : V) :
    fderiv ℝ (a.F 0) x v = a.F 0 x * ampSlope R x v := by
  have h := fixed_line (a.smooth_zero.differentiable (by simp) x) v
  have ht : Tendsto (fun t : ℝ => x+t • v) (𝓝 0) (𝓝 x) := by
    simpa using! (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous fun t : ℝ => x+t • v).tendsto 0
  rw [a.base.self_of_nhds]
  exact h.unique ((amp_deriv R v (fun i => .inr (hx i).sin)).congr_of_eventuallyEq
    (ht.eventually a.base))
end InteriorAt
end
end PolarHeat.Riemann
