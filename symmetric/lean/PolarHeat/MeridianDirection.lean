/-
Recover the polar angle and unit direction of a rotating vector away from both poles.
-/
import PolarHeat.SphericalMeridian
import PolarHeat.RoundArc

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Real Submodule
variable {D : Submodule ℝ T} {r : ℝ}

namespace Meridian
variable {a : T} {z : ℝ → ℝ} {y : ℝ → T} (c : Meridian D r a z y)

def dir (z : ℝ → ℝ) (y : ℝ → T) (t : ℝ) := (sin (arccos (z t)))⁻¹ • y t

include c

theorem angle (t : ℝ) : 0 < sin (arccos (z t)) :=
  sin_pos_of_pos_of_lt_pi (arccos_pos.mpr (c.interior t).2) (arccos_lt_pi.mpr (c.interior t).1)

theorem sine (t : ℝ) : sin (arccos (z t)) • dir z y t = y t :=
  smul_inv_smul₀ (c.angle t).ne' _

theorem direction (hr : 0 < r) (t : ℝ) : dir z y t ∈ D ∧ ‖dir z y t‖ = r := by
  refine ⟨D.smul_mem _ (c.inPart t),?_⟩
  have h := c.norm t
  have ht := sin_sq_add_cos_sq (arccos (z t))
  rw [cos_arccos (c.interior t).1.le (c.interior t).2.le] at ht
  rw [← c.sine t,norm_smul,Real.norm_of_nonneg (c.angle t).le,mul_pow,
    show 1 - z t ^ 2 = sin (arccos (z t)) ^ 2 by linarith] at h
  exact (sq_eq_sq₀ (norm_nonneg _) hr.le).mp (mul_left_cancel₀ (pow_ne_zero _ (c.angle t).ne') h)

theorem d_angle (t : ℝ) :
    HasDerivAt (fun u => arccos (z u)) (⟪dir z y t,a⟫ / r^2) t := by
  have he : ∀ᶠ x in 𝓝 (z t), cos (arccos x) = x := by
    filter_upwards [Ioo_mem_nhds (c.interior t).1 (c.interior t).2] with x hx
    exact cos_arccos hx.1.le hx.2.le
  have hi := HasDerivAt.of_local_left_inverse continuous_arccos.continuousAt
    (hasDerivAt_cos (arccos (z t))) (neg_ne_zero.mpr (c.angle t).ne') he
  have hh := hi.comp t (c.height t)
  rw [inv_neg,neg_mul_neg,← mul_div_assoc,real_inner_comm _ a,← real_inner_smul_left] at hh
  exact hh

end Meridian

end SymmetricPair
end
end PolarHeat
