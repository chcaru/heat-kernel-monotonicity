/-
Exact logarithmic derivative at a perpendicular foot, with the scaled heat value divided by the face amplitude.
-/
import PolarHeat.StratumEarly

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Riemann Face
open scoped ContDiff

variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
variable {c : ℝ}

set_option maxHeartbeats 450000 in
theorem normal_ratio (hh : Line R q d) (ho : ⟪q,d⟫ = 0) (ht : 0 < t)
    (hg : DifferentiableAt ℝ (G t) q) (hz : 0 < G t q) (hc : 0 < c) :
    let u (s : ℝ) := scaledFace R G q d t s / (c * amp R (q+s • d))
    deriv u 0 / u 0 = fderiv ℝ (G t) q d / G t q - ampSlope R q d := by
  have hp : 0 < amp R q := exp_pos _
  have hq : 0 < reversePulse (order R q) t q :=
    mul_pos (rpow_pos_of_pos ht _) (exp_pos _)
  have hj := fixed_line ((reversePulse_smooth (order R q) t).differentiable (by simp) q) d
  rw [reversePulse_first,ho] at hj
  have he := ((fixed_line hg d).mul hj).div (hh.derivative.const_mul c)
    (show c * amp R (q+(0:ℝ) • d) ≠ 0 by simpa using (mul_pos hc hp).ne')
  have hu : deriv (fun s : ℝ => scaledFace R G q d t s / (c * amp R (q+s • d))) 0 =
      _ := he.deriv
  dsimp only
  rw [hu]
  simp only [zero_smul,add_zero,zero_div,mul_zero,Pi.mul_apply,scaledFace]
  field_simp

end
end PolarHeat.Stratum
