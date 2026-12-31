/-
A Duhamel identity for the weak trajectory, with a strictly positive final smoothing time.
-/
import PolarHeat.WeakTrialCurve
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Filter
open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

variable {D : Submodule ℝ V} {G : D →ₗ[ℝ] V} {h : ℝ}

variable {l : StrongDual ℝ V} {A : ℝ → StrongDual ℝ V} {s t : ℝ}

variable {P B : ℝ → V} {ε : ℝ}
theorem Evolution.duhamel (b : Evolution G l A) (p : TestCurve G P B)
    (ht : 0 ≤ t) (he : 0 < ε) :
    A t (P ε) = l (P (t+ε)) - ∫ s in (0:ℝ)..t, A s (B (t+ε-s)) := by
  have hp (s : ℝ) (hs : s ∈ Set.Icc 0 t) : 0 < t+ε-s := by linarith [hs.2]
  have h₁ : ContinuousOn (fun s => A s (P (t+ε-s))) (Set.Icc 0 t) := by
    intro s hs
    apply b.pair hs.1 (tendsto_id.mono_left (nhdsWithin_mono s (Set.Icc_subset_Ici_self)))
    exact (p.at_time (hp s hs)).tendsto.comp
      ((continuous_const.sub continuous_id').continuousWithinAt.tendsto)
  have h₂ : ContinuousOn (fun s => A s (B (t+ε-s))) (Set.Icc 0 t) := by
    intro s hs
    apply b.pair hs.1 (tendsto_id.mono_left (nhdsWithin_mono s (Set.Icc_subset_Ici_self)))
    exact ((p.residual.continuousAt (Ici_mem_nhds (hp s hs))).tendsto.comp
      ((continuous_const.sub continuous_id').continuousWithinAt.tendsto))
  rw [← Set.uIcc_of_le ht] at h₂
  have h₃ := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht h₁
    (fun s hs => b.backwards p hs.1 (hs.2.trans (lt_add_of_pos_right _ he)))
    h₂.neg.intervalIntegrable
  rw [intervalIntegral.integral_neg,add_sub_cancel_left,b.initial,sub_zero] at h₃
  linarith only [h₃]

end
end PolarHeat.Riemann.Diffusion
