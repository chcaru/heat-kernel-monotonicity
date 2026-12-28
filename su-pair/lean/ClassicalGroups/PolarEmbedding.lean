/-
Local exponential criterion for the real and quaternionic models.
-/
import ClassicalGroups.MatrixSlopes
import ClassicalGroups.Bott

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Polar
noncomputable section

open Matching FirstFoot.MetricHeat
open scoped ComplexConjugate InnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  {T : Anti E}


local instance : NormedAlgebra ℚ (Op E) := NormedAlgebra.restrictScalars ℚ ℝ (Op E)

theorem small_exp_mem (T : Anti E) : ∀ᶠ X in 𝓝 (0:Op E),
    NormedSpace.exp X ∈ Set.range (rep (T := T)) → X ∈ T.lie := by
  have h₁ : Tendsto (fun X : Op E => star X) (𝓝 0) (𝓝 0) := by
    simpa using continuous_star.tendsto (0:Op E)
  have h₂ : Tendsto (fun X : Op E => -X) (𝓝 0) (𝓝 0) := by
    simpa using continuous_neg.tendsto (0:Op E)
  have h₃ : Tendsto T.twist (𝓝 0) (𝓝 0) := by
    simpa only [show T.twist 0 = 0 from T.twistMap.map_zero] using (twist_cont T).tendsto 0
  filter_upwards [h₁.eventually log_near_zero,h₂.eventually log_near_zero,
    h₃.eventually log_near_zero,log_near_zero] with X h1 h2 h3 h4
  rintro ⟨P,hP⟩
  have h : NormedSpace.exp (star X) = NormedSpace.exp (-X) := by
    rw [← NormedSpace.star_exp]
    exact left_inv_eq_right_inv (by rw [← hP,rep_left]) (by
      rw [hP,← NormedSpace.exp_add_of_commute (Commute.refl X).neg_right,add_neg_cancel,
        NormedSpace.exp_zero])
  have ht : NormedSpace.exp (T.twist X) = NormedSpace.exp X := by
    rw [← show T.twist (NormedSpace.exp X) = NormedSpace.exp (T.twist X) from
      NormedSpace.map_exp T.ringMap (twist_cont T) X,← hP,rep_fixed]
  exact ⟨h1.symm.trans ((congrArg logarithm h).trans h2),
    h3.symm.trans ((congrArg logarithm ht).trans h4)⟩

def embedded (T : Anti E) : MatrixData (↥(group T)) T.lie :=
  ⟨rep,rep_injective,rep_continuous,rep_one,rep_mul,fun _ h => exp_mem h,small_exp_mem T⟩
end
end HeatKernel.ClassicalGroups.Polar
