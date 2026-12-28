/-
The Morse--Bott criterion for the SU(3) heat kernel. The chart statements hold in open neighborhoods.
-/
import ClassicalGroups.CriticalVelocities

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)

variable {t x y : ℝ} {P Q : SU 3} {X Y Z : Mat 3}

def MorseBott (t : ℝ) : Prop :=
  (∃ F : Mat 3 → ℝ, ContDiff ℝ ∞ F ∧ ∀ P : SU 3, F P.val = density t P) ∧
  ∀ P : SU 3, stationary t P →
    (∀ᶠ M in 𝓝 P.val, ContDiffAt ℝ 2 (chart P) M ∧ patch P (chart P M) = M ∧
      ((∃ Q : SU 3, Q.val = M) ↔ Tangent (chart P M)) ∧
      ((∃ Q : SU 3, Q.val = M ∧ stationary t Q) ↔ chart P M ∈ rad t P)) ∧
    ContDiff ℝ ∞ (patch P) ∧ patch P 0 = P.val ∧ chart P P.val = 0 ∧
    (∀ᶠ X in 𝓝 (0:Mat 3), chart P (patch P X) = X ∧
      ((∃ Q : SU 3, Q.val = patch P X) ↔ Tangent X) ∧
      ((∃ Q : SU 3, Q.val = patch P X ∧ stationary t Q) ↔ X ∈ rad t P)) ∧
    (∀ X : Mat 3, X ∈ rad t P ↔ velocity t P X)

theorem bott (ht : 0 < t) : MorseBott t := by
  have hn : 0 < 3 := by decide
  refine ⟨⟨fun M => (MatrixHeat.field hn t M).re,
    Complex.reCLM.contDiff.comp ((MatrixHeat.field_smooth hn ht).restrict_scalars ℝ),
    fun P => by simp only [MatrixHeat.field_value hn ht,Complex.ofReal_re]⟩,fun P hp =>
      ⟨chart_right ht hp,contDiff_const.mul MetricHeat.exp_smooth,patch_zero _,chart_identity _,
        straighten ht hp,radical_iff_velocity ht hp⟩⟩
end
end HeatKernel.FirstFoot.Triangle
