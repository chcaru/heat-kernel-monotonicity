/-
Take a real slice before integrating. The local power series still
represents the real part of the integral.
-/
import AnalyticMix.Integral
import AnalyticMix.Slices

open Finset Filter Real
open scoped Topology ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open Metric MeasureTheory

variable {d : ℕ} {F : ℝ → Plane d → ℂ} {S : Set ℝ} {ν : Measure ℝ}
    {w : ℝ → ℝ} {r : ℝ}

theorem real_integral (h : ∀ t ∈ S, ContDiff ℂ ∞ (F t))
    (hc : ContinuousOn (Function.uncurry F) (S ×ˢ Set.univ))
    (hs : MeasurableSet S) (hr : 0 < r)
    (hw : Integrable w (ν.restrict S))
    (hb : ∀ t ∈ S, ∀ z ∈ closedBall (0:Plane d) r, ‖F t z‖ ≤ w t) :
    AnalyticAt ℝ (fun x => ∫ t in S, (F t (embed d x)).re ∂ν) 0 := by
  let K := fun z => ∫ t in S, F t z ∂ν
  have ha : AnalyticAt ℝ K (embed d 0) := by
    rw [map_zero]
    exact (analytic_integral h hc hs hr hw hb).restrictScalars
  have he : AnalyticAt ℝ (fun x => (K (embed d x)).re) 0 :=
    (Complex.reCLM.analyticAt _).comp (ha.comp ((embed d).analyticAt _))
  refine he.congr ?_
  filter_upwards [closedBall_mem_nhds (0:Fin d → ℝ) hr] with x hx
  have hz : embed d x ∈ closedBall (0:Plane d) r := by
    rw [mem_closedBall,dist_zero_right] at hx ⊢
    exact embed_bound hr.le hx
  have hf : ContinuousOn (fun t => F t (embed d x)) S :=
    hc.comp (f := fun t => (t,embed d x)) (continuous_id.prodMk continuous_const).continuousOn
      (fun _ ht => ⟨ht,Set.mem_univ _⟩)
  have hi : Integrable (fun t => F t (embed d x)) (ν.restrict S) :=
    hw.mono' (hf.aestronglyMeasurable hs) ((ae_restrict_mem hs).mono
      (fun t ht => hb t ht _ hz))
  exact (integral_re hi).symm

end
end HeatKernel.FirstFoot.AnalyticMix
