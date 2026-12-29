/-
Symmetry, commuting isometries and the null space of the second moment.
-/
import PolarHeat.FeatureMoment
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open MeasureTheory Filter InnerProductSpace
open scoped RealInnerProductSpace Topology

namespace PolarHeat.Representation
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ] {b : X → H}

lemma inner_moment (μ : Measure X) [IsFiniteMeasure μ] (hb : Continuous b) (u v : H) :
    ⟪u,moment μ b v⟫ = ∫ x, ⟪b x,u⟫ * ⟪b x,v⟫ ∂μ := by
  have hi := (continuous_one hb).integrable_of_hasCompactSupport (μ := μ)
    (.of_compactSpace _)
  rw [moment,ContinuousLinearMap.integral_apply hi]
  have ht := ((continuous_one hb).clm_apply (continuous_const (y := v))).integrable_of_hasCompactSupport
    (μ := μ) (.of_compactSpace _)
  rw [← integral_inner ht]
  simp only [rankOne_apply,real_inner_smul_right,real_inner_comm u,mul_comm]

lemma symmetric (μ : Measure X) [IsFiniteMeasure μ] (hb : Continuous b) :
    (moment μ b).toLinearMap.IsSymmetric := by
  intro u v
  change ⟪moment μ b u,v⟫ = ⟪u,moment μ b v⟫
  rw [real_inner_comm,inner_moment μ hb,inner_moment μ hb]
  simp only [mul_comm]

lemma kernel [μ.IsOpenPosMeasure] (hb : Continuous b) {v : H}
    (hv : moment μ b v = 0) (x : X) : ⟪b x,v⟫ = 0 := by
  have hi := inner_moment μ hb v v
  rw [hv,inner_zero_right] at hi
  let f := fun x => ⟪b x,v⟫ * ⟪b x,v⟫
  have hc : Continuous f := (hb.inner continuous_const).mul (hb.inner continuous_const)
  have hn : 0 ≤ f := fun x => mul_self_nonneg _
  have he : f =ᵐ[μ] 0 := (integral_eq_zero_iff_of_nonneg hn
    (hc.integrable_of_hasCompactSupport (.of_compactSpace _))).mp hi.symm
  exact mul_self_eq_zero.mp (congrFun ((hc.ae_eq_iff_eq μ continuous_const).mp he) x)

theorem commutes (μ : Measure X) [IsFiniteMeasure μ] (hb : Continuous b)
    (e : X ≃ᵢ X) (hm : μ.map e = μ) (U : H ≃ₗᵢ[ℝ] H) (hu : ∀ x, U (b x) = b (e x))
    (v : H) : moment μ b (U v) = U (moment μ b v) := by
  have he : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  apply ext_inner_left ℝ
  intro u
  obtain ⟨w,rfl⟩ := U.surjective u
  rw [U.inner_map_map,inner_moment μ hb,inner_moment μ hb]
  have h := he.integral_map (μ := μ) (fun x => ⟪b x,U w⟫ * ⟪b x,U v⟫)
  simpa only [hm,← hu,U.inner_map_map] using h

end
end PolarHeat.Representation
