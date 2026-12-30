/-
The Jacobi ratio with either orientation and the exceptional values on the incident walls.
-/
import PolarHeat.StratumFormula

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Riemann Geometry
open scoped ContDiff
variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}

def ordinary (R : ι → Factor V) (q : V) :=
  univ.filter fun i => 0 < |⟪(R i).a,q⟫| ∧ |⟪(R i).a,q⟫| < 1

def ratio (x : ℝ) := (π*|x|) / sin (π*|x|)

theorem sine_range {a : ℝ} (ha : 0 < |a|) (hb : |a| < 1) :
    0 < sin (π*|a|) := sin_pos_of_pos_of_lt_pi (by positivity)
      (by simpa using mul_lt_mul_of_pos_left hb pi_pos)

theorem ratio_eq {a : ℝ} (ha : 0 < |a|) (hb : |a| < 1) (m : ℝ) :
    exp (m * logFactor a) = ratio a ^ m := by
  have hs := sine_range ha hb
  have he : sinc (π*a) = sinc (π*|a|) := by
    rcases le_total 0 a with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,mul_neg,sinc_neg]
  have hv : ratio a = (sinc (π*|a|))⁻¹ := by
    rw [ratio,sinc_of_ne_zero (by positivity),inv_div]
  have ht : 0 < ratio a := div_pos (by positivity) hs
  rw [rpow_def_of_pos ht,hv,log_inv,logFactor,he,mul_comm]

theorem incident_value {a : ℝ} (ha : a = 0 ∨ |a| = 1) :
    sin (π*a) = 0 ∧ logFactor a = 0 := by
  rcases ha with h|h
  · simp [h,logFactor]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp h with h|h <;>
    simp [h,logFactor,sinc_of_ne_zero pi_ne_zero]

end
end PolarHeat.Stratum
