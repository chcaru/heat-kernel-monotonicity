/-
Orthogonal reflection and scaling reduce every one-direction moment to a scalar.
-/
import PolarHeat.RoundCoordinates

open MeasureTheory Metric Finset Filter Module
open scoped RealInnerProductSpace Topology ContDiff

namespace PolarHeat.Round.Harmonics
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {u v w : V}

variable [Nontrivial V]

theorem same_norm (hu : ‖u‖ = ‖v‖) (n : ℕ) :
    mean (Xc u ^ n) = mean (Xc v ^ n) := by
  let T := (ℝ ∙ (u-v))ᗮ.reflection
  have e : T u = v := Submodule.reflection_sub hu
  have hh := invariant T ⇑(Xc v ^ n)
  have he : (fun x : S V => (Xc v ^ n) (act T x)) = ⇑(Xc u ^ n) := by
    funext x
    rw [ContinuousMap.pow_apply,ContinuousMap.pow_apply,← e,Xc_apply,Xc_apply]
    exact congrArg (· ^ n) (T.inner_map_map u x.val)
  rw [he] at hh
  exact hh

def pole (V : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [Nontrivial V] : V :=
  stdOrthonormalBasis ℝ V ⟨0,Module.finrank_pos⟩

omit [MeasurableSpace V] [BorelSpace V] in
lemma norm_pole : ‖pole V‖ = 1 := OrthonormalBasis.norm_eq_one _ _

theorem pure (x : V) (n : ℕ) :
    mean (Xc x ^ n) = ‖x‖ ^ n * mean (Xc (pole V) ^ n) := by
  have h : ‖x‖ = ‖‖x‖ • pole V‖ := by rw [norm_smul,norm_pole,mul_one,Real.norm_of_nonneg (norm_nonneg _)]
  rw [same_norm h,map_smul]
  have he : (‖x‖ • Xc (pole V)) ^ n = ‖x‖ ^ n • (Xc (pole V) ^ n) := by
    ext1 y
    simp [mul_pow]
  rw [he,map_smul,smul_eq_mul]

end
end PolarHeat.Round.Harmonics
