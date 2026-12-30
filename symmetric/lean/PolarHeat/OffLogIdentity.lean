/-
An exact logarithmic germ identity in the off-cut region separates the spatial phase.
-/
import PolarHeat.LogProfileLimit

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

lemma log_germ (ht : 0 < t) (hp : ∀ y, 0 < G t y) :
    log ∘ G t =ᶠ[𝓝 x]
      log ∘ a.package.profile t - t⁻¹ • (heatPhase : V → ℝ) -
        fun _ => log a.package.mass + exponent R * log t := by
  filter_upwards [a.package.profile_eq] with y hy
  have hm := a.package.positive
  have hb := Real.rpow_pos_of_pos ht (exponent R)
  simp only [Function.comp_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,hy t ht]
  rw [log_mul (mul_pos (hp y) hm).ne' (reversePulse_pos _ ht _).ne',
    log_mul (hp y).ne' hm.ne',reversePulse,log_mul hb.ne' (exp_pos _).ne',
    log_rpow ht,log_exp]
  ring

end InteriorAt
end
end PolarHeat.Riemann
