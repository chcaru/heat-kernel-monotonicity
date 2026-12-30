/-
The radial first transport law follows from the heat equation and the differentiated local expansion.
-/
import PolarHeat.InteriorProfileLaw
import PolarHeat.InteriorGradient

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

variable [FiniteDimensional ℝ V] {G F : ℝ → V → ℝ} {b : ℕ} {n m : ℝ}
    {f g : V → ℝ}

namespace InteriorAt
variable (a : InteriorAt R x G)

lemma divergence_limit (hx : Generic R x) :
    Tendsto a.speed (𝓝[>] (0:ℝ))
      (𝓝 (radialOp R (a.F 0) x +
        (ampSlope R x x * a.poly.linear x - fderiv ℝ a.poly.linear x x))) := by
  have ht : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := ht.mul (((a.tail_value.comp (atStart_fix x)).const_mul
    (ampSlope R x x)).sub ((a.tail_gradient x).comp (atStart_fix x)))
  rw [zero_mul] at h
  have hd := a.radial_limit.add (h.const_add
    (ampSlope R x x * a.poly.linear x - fderiv ℝ a.poly.linear x x))
  rw [add_zero] at hd
  refine hd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have hp : 0 < t := ht'
  rw [speed,a.decompose hp,a.split_gradient hp,a.base_gradient hx]
  simp only [id,Function.comp_apply,Function.uncurry]
  field_simp
  ring

lemma recurrence (hx : Generic R x)
    (hf : ∀ t, 0 < t → ContDiffAt ℝ 2 (G t) x)
    (h : ∀ t, 0 < t → HasDerivAt (fun s => G s x) (radialOp R (G t) x) t) :
    a.poly.linear x = radialOp R (a.F 0) x +
      (ampSlope R x x * a.poly.linear x - fderiv ℝ a.poly.linear x x) :=
  right_coefficient (fun t ht => a.equation hx ht (hf t ht) (h t ht))
    ((a.package.initial (by have := a.order; omega)).comp (atStart_fix x))
    a.ray_limit (a.divergence_limit hx)

include a in
theorem first_transport (hx : Generic R x)
    (hf : ∀ t, 0 < t → ContDiffAt ℝ 2 (G t) x)
    (h : ∀ t, 0 < t → HasDerivAt (fun s => G s x) (radialOp R (G t) x) t) :
    correction R G x + D x (correction R G) x = radialOp R (amp R) x / amp R x := by
  have hp : a.F 0 x ≠ 0 := by rw [a.base.self_of_nhds];exact (exp_pos _).ne'
  have he : correction R G =ᶠ[𝓝 x] a.poly.linear / a.F 0 := by
    filter_upwards [a.linear_germ,a.base] with y hy hz
    simp only [Pi.div_apply,correction,hy,hz]
  have hc := (fixed_line (a.poly.first.differentiable (by simp) x) x).div
    (fixed_line (a.smooth_zero.differentiable (by simp) x) x)
    (show a.F 0 (x+(0:ℝ) • x) ≠ 0 by simpa)
  have hd := fixed_line ((a.poly.first.contDiffAt.div
    a.smooth_zero.contDiffAt hp).differentiableAt (by simp)) x
  have hh := hd.unique hc
  simp only [zero_smul,add_zero,a.base_gradient hx] at hh
  rw [D,he.fderiv_eq,he.self_of_nhds,← a.base.self_of_nhds,← radial_agree R a.base,hh,Pi.div_apply]
  field_simp
  linear_combination a.recurrence hx hf h
end InteriorAt
end
end PolarHeat.Riemann
