/-
Logarithmic slopes and the quotient rule for the first correction.
-/
import PolarHeat.InteriorGradient
import PolarHeat.ShiftedRay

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

lemma ratio (ht : 0 < t) (h : DifferentiableAt ℝ (G t) y) (hp : 0 < G t y)
    (he : a.package.profile t =ᶠ[𝓝 y] fun z =>
      G t z * a.package.mass * reversePulse (exponent R) t z) (v : V) :
    Face.drift G v (t,y) = fderiv ℝ (a.package.profile t) y v / a.package.profile t y := by
  have hm := a.package.positive
  have hr := reversePulse_pos (exponent R) ht y
  rw [he.fderiv_eq,he.self_of_nhds,
    fixed_mul (h.mul_const _) ((reversePulse_smooth _ _).differentiable (by simp) _),
    fixed_mul h (differentiableAt_const _),reversePulse_first]
  simp only [Face.drift,D,fderiv_const_apply,_root_.zero_apply,
    real_inner_comm y v]
  field_simp
  ring

lemma slope_germ (hx : Star R x) (v : V) :
    (fun y => ampSlope R y v) =ᶠ[𝓝 x]
      (fun y => fderiv ℝ (a.F 0) y v / a.F 0 y) := by
  filter_upwards [hx.open,a.base.eventuallyEq_nhds] with z hz h
  have hf : ∀ i, ⟪(R i).a,z⟫ = 0 ∨ sin (π * ⟪(R i).a,z⟫) ≠ 0 := by
    intro i
    by_cases h : ⟪(R i).a,z⟫ = 0
    · exact .inl h
    exact .inr (Triple.active.sin ⟨abs_pos.mpr h,hz i⟩)
  have ht : Tendsto (fun t : ℝ => z+t • v) (𝓝 0) (𝓝 z) := by
    simpa using! (continuous_const.add (continuous_id.smul continuous_const) :
      Continuous fun t : ℝ => z+t • v).tendsto 0
  have hh := (fixed_line (a.smooth_zero.differentiable (by simp) z) v).unique
    ((amp_deriv R v hf).congr_of_eventuallyEq (ht.eventually h))
  rw [hh,h.self_of_nhds,mul_div_cancel_left₀ _ (show amp R z ≠ 0 from (exp_pos _).ne')]

lemma coefficient_derivative (v : V) :
    D v (correction R G) x =
      (fderiv ℝ a.poly.linear x v * a.F 0 x -
        a.poly.linear x * fderiv ℝ (a.F 0) x v) / (a.F 0 x * a.F 0 x) := by
  have hp : a.F 0 x ≠ 0 := by rw [a.base.self_of_nhds];exact (exp_pos _).ne'
  have he : correction R G =ᶠ[𝓝 x] a.poly.linear / a.F 0 := by
    filter_upwards [a.linear_germ,a.base] with y hy hz
    simp only [Pi.div_apply,correction,hy,hz]
  have hc := (fixed_line (a.poly.first.differentiable (by simp) x) v).div
    (fixed_line (a.smooth_zero.differentiable (by simp) x) v)
    (show a.F 0 (x+(0:ℝ) • v) ≠ 0 by simpa)
  rw [D,he.fderiv_eq,← sq]
  simpa using (fixed_line ((a.poly.first.contDiffAt.div
    a.smooth_zero.contDiffAt hp).differentiableAt (by simp)) v).unique hc
end InteriorAt
end
end PolarHeat.Riemann
