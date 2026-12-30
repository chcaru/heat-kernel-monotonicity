/-
A single intrinsic remainder defined using the kernel and its two leading coefficients.
-/
import PolarHeat.NormalizedTail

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

def offError (R : ι → Factor V) (G : ℝ → V → ℝ) (t : ℝ) (y : V) :=
  G t y * heatMass R G * reversePulse (exponent R) t y / amp R y - (1+t*correction R G y)

namespace InteriorAt
variable (a : InteriorAt R x G)

theorem off_germ :
    ∀ᶠ y in 𝓝 x, ∀ t, 0 < t → offError R G t y = (t^2 • a.normalizedTail t) y := by
  filter_upwards [a.package.profile_eq,a.base,a.linear_germ] with y hy hb hl t ht
  have hp : a.F 0 y ≠ 0 := hb.trans_ne (exp_pos _).ne'
  rw [offError,a.mass_eq,← hy _ ht,a.decompose ht,correction,hl,← hb,
    Pi.smul_apply,smul_eq_mul,normalizedTail]
  field_simp
  ring

include a in
theorem off_formula :
    ∀ᶠ y in 𝓝 x, ∀ t, 0 < t →
      G t y = (heatMass R G)⁻¹ * pulse (exponent R) t y * amp R y *
        (1+t*correction R G y + offError R G t y) := by
  filter_upwards [a.relative_formula,a.base,a.linear_germ,a.off_germ] with y hy hb hl he t ht
  refine (hy t ht).trans ?_
  rw [he t ht,correction,hl,← hb,Pi.smul_apply,smul_eq_mul,normalizedTail,relative,div_eq_mul_inv]
  ring

end InteriorAt

end
end PolarHeat.Riemann
