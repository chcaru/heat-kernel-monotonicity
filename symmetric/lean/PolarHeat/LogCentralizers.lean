/-
Near zero, commuting with the exponential already implies commuting with its generator.
-/
import PolarHeat.BracketExponential
import PolarHeat.SmoothInverse

open Filter NormedSpace
open scoped Topology ContDiff

namespace PolarHeat.MatrixFlow
noncomputable section

variable {R : Type} [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
variable {A B C : R} {r : ℝ}

open Geometry

theorem local_commutation :
    ∀ᶠ A : R in 𝓝 0, ∀ B : R, Commute B (exp A) → Commute B A := by
  have h : ∀ᶠ A : R in 𝓝 0, ContDiffAt ℝ ∞ NormedSpace.exp A :=
    .of_forall fun _ => MatrixFlow.smooth.contDiffAt
  filter_upwards [nearby_invertible (A := ContinuousLinearEquiv.refl ℝ R) h
    hasFDerivAt_exp_zero] with A ha
  obtain ⟨L,hL⟩ := ha
  intro B hb
  have e := exp_bracket B A
  rw [hL.fderiv,Ring.lie_def B (exp A),hb.eq,sub_self] at e
  have t : ⁅B,A⁆ = 0 := L.injective ((show L ⁅B,A⁆ = 0 from e).trans (map_zero L).symm)
  rw [Ring.lie_def,sub_eq_zero] at t
  exact t

end
end PolarHeat.MatrixFlow
