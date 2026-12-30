/-
Remove the Gaussian and the principal determinant in the exact local identity, with the mass set by the diagonal limit.
-/
import PolarHeat.RelativeCoefficient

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

lemma relative_formula :
    ∀ᶠ y in 𝓝 x, ∀ t, 0 < t →
      G t y = (heatMass R G)⁻¹ * pulse (exponent R) t y * amp R y *
        (1 + t * a.relative t y) := by
  filter_upwards [a.package.profile_eq,a.base] with y hy hb t ht
  have he : amp R y * (1 + t * a.relative t y) = a.package.profile t y := by
    have hn : a.F 0 y ≠ 0 := hb.trans_ne (exp_pos _).ne'
    rw [←hb,relative,a.decompose ht]
    field_simp
    ring
  rw [a.mass_eq,mul_assoc _ (amp R y),he,hy t ht]
  symm
  calc
    _ = G t y * (a.package.mass⁻¹ * a.package.mass) *
        (pulse (exponent R) t y * reversePulse (exponent R) t y) := by ring
    _ = _ := by rw [inv_mul_cancel₀ a.package.positive.ne',reversePulse_mul _ ht,mul_one,mul_one]

end InteriorAt
end
end PolarHeat.Riemann
