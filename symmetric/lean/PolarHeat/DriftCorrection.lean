/-
The next coefficient of the logarithmic slope, with a joint space-time limit on the open star.
-/
import PolarHeat.InteriorRatio
import PolarHeat.GrassmannianTest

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

include a in
theorem drift_correction (hx : Star R x) (hg : ∀ t, 0 < t → Differentiable ℝ (G t))
    (hp : ∀ t, 0 < t → ∀ z, 0 < G t z) (v : V) :
    Tendsto (fun p : ℝ × V => (Face.drift G v p - ampSlope R p.2 v) / p.1)
      (atStart x) (𝓝 (D v (correction R G) x)) := by
  have ht : Tendsto (@Prod.fst ℝ V) (atStart x) (𝓝 0) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have hv := ((a.poly.first.continuous.tendsto _).comp (tendsto_snd (f := 𝓝[>] (0:ℝ))
    (g := 𝓝 x))).add (ht.mul a.tail_value)
  have hd := (((smoothD a.poly.first v).continuous.tendsto _).comp
    (tendsto_snd (f := 𝓝[>] (0:ℝ)) (g := 𝓝 x))).add (ht.mul (a.tail_gradient v))
  rw [zero_mul,add_zero] at hv hd
  have hb := (a.smooth_zero.continuous.tendsto x).comp (tendsto_snd (f := 𝓝[>] (0:ℝ)))
  have hl := ((smoothD a.smooth_zero v).continuous.tendsto x).comp (tendsto_snd (f := 𝓝[>] (0:ℝ)))
  have hn : a.F 0 x ≠ 0 := by rw [a.base.self_of_nhds];exact (exp_pos _).ne'
  have hi := a.package.initial (by have := a.order; omega)
  rw [a.coefficient_derivative]
  refine (((hd.mul hb).sub (hv.mul hl)).div (hi.mul hb) (mul_ne_zero hn hn)).congr' ?_
  filter_upwards [atStart_pos,hi.eventually_ne hn,hb.eventually_ne hn,
    tendsto_snd.eventually (a.slope_germ hx v),
    tendsto_snd.eventually a.package.profile_eq.eventually_nhds] with p ht h₁ h₂ h₃ h₄
  have hr := a.ratio ht (hg _ ht _) (hp _ ht _) (h₄.mono fun _ hy => hy _ ht) v
  rw [show Face.drift G v p = _ from hr,h₃]
  simp only [Function.comp_apply,Function.uncurry,Pi.div_apply,D] at h₁ h₂ ⊢
  rw [a.split_gradient ht]
  field_simp
  rw [a.decompose ht]
  ring
end InteriorAt
end
end PolarHeat.Riemann
