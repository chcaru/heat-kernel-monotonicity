/-
Recover continuity of the Taylor coefficients from joint continuity.
No regularity of the family in the parameter beyond continuity is needed.
-/
import AnalyticMix.Taylor
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

open Finset Filter Real
open scoped Topology ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open Metric MeasureTheory

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [ProperSpace E]
    {F : ℝ → E → ℂ} {S : Set ℝ} {ν : Measure ℝ} {w : ℝ → ℝ} {r : ℝ}

theorem coeff_cont (h : ∀ t ∈ S, ContDiff ℂ ∞ (F t))
    (hc : ContinuousOn (Function.uncurry F) (S ×ˢ Set.univ)) (k : ℕ) :
    ContinuousOn (fun t => coeff (F t) k) S := by
  let B := closedBall (0:E) 1
  letI : CompactSpace B := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let f : C(S × B,ℂ) := ⟨fun p => F p.1.val p.2.val,
    hc.comp_continuous ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd))
      (fun p => ⟨p.1.property,Set.mem_univ _⟩)⟩
  rw [continuousOn_iff_continuous_restrict,continuous_iff_continuousAt]
  intro t
  have h0 : Tendsto (fun u : S => dist (f.curry u) (f.curry t) * rate 1 ^ k) (𝓝 t) (𝓝 0) := by
    simpa only [Pi.mul_apply,dist_self,zero_mul] using!
      (((f.curry.continuous.dist continuous_const).mul continuous_const).tendsto t :
        Tendsto (fun u : S => dist (f.curry u) (f.curry t) * rate 1 ^ k) _ (𝓝 _))
  apply tendsto_iff_dist_tendsto_zero.mpr
  refine squeeze_zero (fun _ => dist_nonneg) (fun u => ?_) h0
  have ht := h t.val t.property
  have hu := h u.val u.property
  change dist (coeff (F u.val) k) (coeff (F t.val) k) ≤ _
  have hm (z : E) (hz : z ∈ closedBall (0:E) 1) :
      ‖(F u.val-F t.val) z‖ ≤ dist (f.curry u) (f.curry t) := by
    rw [Pi.sub_apply,← dist_eq_norm_sub]
    exact ContinuousMap.dist_apply_le_dist (f := f.curry u) (g := f.curry t) (⟨z,hz⟩ : B)
  rw [dist_eq_norm_sub]
  have he := coeff_bound (f := F u.val - F t.val) (hu.sub ht) zero_lt_one hm k
  rw [coeff,iteratedFDeriv_sub_apply (contDiff_infty.mp hu k).contDiffAt
    (contDiff_infty.mp ht k).contDiffAt] at he
  erw [smul_sub] at he
  exact he

theorem coeff_integrable (h : ∀ t ∈ S, ContDiff ℂ ∞ (F t))
    (hc : ContinuousOn (Function.uncurry F) (S ×ˢ Set.univ))
    (hs : MeasurableSet S) (hr : 0 < r)
    (hw : Integrable w (ν.restrict S))
    (hb : ∀ t ∈ S, ∀ z ∈ closedBall (0:E) r, ‖F t z‖ ≤ w t) (k : ℕ) :
    Integrable (fun t => coeff (F t) k) (ν.restrict S) :=
  (hw.mul_const (rate r ^ k)).mono' ((coeff_cont h hc k).aestronglyMeasurable hs)
    ((ae_restrict_mem hs).mono fun t ht => coeff_bound (h t ht) hr (hb t ht) k)

end
end HeatKernel.FirstFoot.AnalyticMix
