/-
All usual piecewise C¹ paths are included in the length comparison.
Here the competitor length is written as an ordinary integral.
-/
import FirstFoot.Subsegments
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open Matrix Real Set MeasureTheory intervalIntegral

namespace HeatKernel.FirstFoot.Turns
noncomputable section

variable {n : ℕ} {g V : ℝ → Mat n} {X : Mat n}

/-- The speed can be discontinuous at the corners. Only its integral,
its continuity elsewhere, and the entrywise velocity off the corners enter. -/
theorem integral_length (hg : WithinSU g) (hc : ContinuousEntries g) (S : Finset ℝ)
    (hi : IntegrableOn (fun r => √(speedSq (V r))) (Icc (0:ℝ) 1))
    (hv : ∀ s ∈ Ioo (0:ℝ) 1, s ∉ S →
      VelocityAt g (V s) s ∧ ContinuousAt (fun r => √(speedSq (V r))) s) :
    HasLength g (∫ r in (0:ℝ)..1, √(speedSq (V r))) := by
  let speed := fun r => √(speedSq (V r))
  have hI : IntegrableOn speed (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le zero_le_one]
    exact hi
  have hd := continuousOn_primitive_interval hI
  rw [uIcc_of_le zero_le_one] at hd
  refine ⟨hg,hc,S,_,hd,integral_same, rfl,?_⟩
  intro s hs hS
  obtain ⟨h,h'⟩ := hv s hs hS
  refine ⟨V s,h,integral_hasDerivAt_right ?_ ?_ h'⟩
  · exact (intervalIntegrable_iff_integrableOn_Icc_of_le hs.1.le).mpr
      (hi.mono_set (Icc_subset_Icc_right hs.2.le))
  exact ⟨Icc (0:ℝ) 1,Icc_mem_nhds hs.1 hs.2,hi.aestronglyMeasurable⟩

theorem Minimizing.integral (h : Minimizing X)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hg : WithinSU g) (hc : ContinuousEntries g)
    (h0 : g 0 = NormedSpace.exp (a • X)) (h1 : g 1 = NormedSpace.exp (b • X))
    (S : Finset ℝ) (hi : IntegrableOn (fun r => √(speedSq (V r))) (Icc (0:ℝ) 1))
    (hv : ∀ s ∈ Ioo (0:ℝ) 1, s ∉ S →
      VelocityAt g (V s) s ∧ ContinuousAt (fun r => √(speedSq (V r))) s) :
    (b-a)*√(cost X) ≤ ∫ r in (0:ℝ)..1, √(speedSq (V r)) :=
  (h a b ha hab hb).2 _ _ (integral_length hg hc S hi hv) h0 h1

end
end HeatKernel.FirstFoot.Turns
