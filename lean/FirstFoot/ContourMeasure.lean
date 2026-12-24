/-
The graph produces one measure for all labels, with no regularity assumption on endpoint slopes.
-/
import FirstFoot.ContourShift
import FirstFoot.ArcWeights

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section


open Set MeasureTheory
open scoped Interval

namespace Contour

def law (F : ℂ → ℂ) (x : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Ioo 0 π)).withDensity (fun t => ENNReal.ofReal (density F x t))

theorem interior (F : ℂ → ℂ) (x : ℝ → ℝ) : ∀ᵐ t ∂law F x, t ∈ Ioo 0 π :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioo)

namespace Graph

variable {J F : ℂ → ℂ} {x : ℝ → ℝ} (G : Graph J F x)
include G

theorem measurable :
    AEMeasurable (fun t => ENNReal.ofReal (density F x t)) (volume.restrict (Ioo 0 π)) := by
  apply AEMeasurable.ennreal_ofReal
  refine ContinuousOn.aemeasurable ?_ measurableSet_Ioo
  intro t ht
  have ha : ContinuousAt (fun y => pt (x y) y) t :=
    (G.diff _ ht).continuousAt.ofReal.add (continuousAt_id.ofReal.mul_const _)
  have hf := G.entire.continuous.continuousAt.comp (f := fun y => pt (x y) y) ha
  have hr := Complex.continuous_re.continuousAt.comp (x := t) hf
  have hi := Complex.continuous_im.continuousAt.comp (x := t) hf
  exact ((((continuous_sin.continuousAt.div_const 2).mul (((hr.pow 2).add
    (hi.pow 2)).div hi (G.up _ ht).ne')).div_const π)).continuousWithinAt

theorem change {a : ℝ → ℝ} (hi : IntegrableOn (fun t => density F x t * a t) (Ioo 0 π)) :
    Integrable a (law F x) ∧
    (∫ t, a t ∂law F x) = ∫ t in Ioo 0 π, density F x t * a t := by
  have hs : ∀ᵐ t ∂volume.restrict (Ioo 0 π), ENNReal.ofReal (density F x t) < ⊤ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have he : (fun t => (ENNReal.ofReal (density F x t)).toReal • a t) =ᵐ[volume.restrict
      (Ioo 0 π)] fun t => density F x t * a t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    rw [ENNReal.toReal_ofReal (G.positive ht).le,smul_eq_mul]
  exact ⟨(integrable_withDensity_iff_integrable_smul₀' G.measurable hs).mpr
    (Integrable.congr hi he.symm),
    (integral_withDensity_eq_integral_toReal_smul₀ G.measurable hs a).trans (integral_congr_ae he)⟩

/-- A single ordinary cosine integral at the common tilt is enough. -/
theorem arc {X d : ℤ → ℝ} {c : ℝ} (hx : StrictMono X)
    (ht : Inside X (x π)) (hi : Inside X c)
    (hc : ∀ i, (∫ t in Ioo 0 π, (tested F (X i) (pt c t)).re) = d i * π) :
    ArcWeights X d (law F x) x id := by
  have h (i : ℤ) := G.segment hx ht hi i
  refine ⟨(interior F x).mono fun _ he => Ioo_subset_Ico_self he,
    fun i => (G.change (a := fun t => Circle.k (cos t) (X i-x t)) (h i).1).1, fun i => ?_⟩
  have he := (G.change (a := fun t => Circle.k (cos t) (X i-x t)) (h i).1).2
  exact he.trans ((h i).2.trans (by rw [hc,mul_div_cancel_right₀ _ pi_pos.ne']))

end Graph

end Contour

end
end HeatKernel.FirstFoot
