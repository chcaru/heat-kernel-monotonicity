/-
Spatial log differences are Lipschitz at each pair of fixed positive times.
-/
import PolarHeat.HeatLipschitz

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open PDE MeasureTheory Metric Module Bridge

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M}
    {a b x y : X} {r t s h : ℝ}


variable {K : ℝ → X → X → ℝ} [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [CompactSpace X] [FiniteDimensional ℝ V]

namespace Bridge

lemma log_lip {a b m : ℝ} (hm : 0 < m) (ha : m ≤ a) (hb : m ≤ b) :
    |log a - log b| ≤ |a-b| / m := by
  have aux (x y) (hx : m ≤ x) (hy : m ≤ y) : log x - log y ≤ |x-y| / m := by
    have hp := hm.trans_le hx
    have hq := hm.trans_le hy
    rw [← Real.log_div hp.ne' hq.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hp hq)).trans ?_
    rw [div_sub_one hq.ne']
    exact (div_le_div_of_nonneg_right (le_abs_self _) hq.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hm hy)
  rw [abs_le]
  exact ⟨by linarith [aux b a hb ha,show |b-a| / m = |a-b| / m by rw [abs_sub_comm]],aux a b ha hb⟩

lemma log_lipschitz (p : LaplaceData μ K) (D : RadialMetric R T) (ht : 0 < t) :
    ∃ C ≥ (0:ℝ), ∀ x y, |4*t * log (K t T.pole x) - 4*t * log (K t T.pole y)| ≤ C * dist x y := by
  have hc : Continuous (K t T.pole) := (p.kernel.joint t ht).comp
    (continuous_const.prodMk continuous_id)
  obtain ⟨z,_,hz⟩ := isCompact_univ.exists_isMinOn ⟨T.pole,Set.mem_univ _⟩ hc.continuousOn
  obtain ⟨C,hC,h⟩ := p.lipschitz D ht
  have hp := p.kernel.pos _ ht T.pole z
  refine ⟨4*t*C/K t T.pole z,by positivity,fun x y => ?_⟩
  rw [← mul_sub,abs_mul,abs_of_pos (show 0 < 4*t by positivity)]
  refine (mul_le_mul_of_nonneg_left ((log_lip hp (hz (Set.mem_univ x)) (hz (Set.mem_univ y))).trans
    (div_le_div_of_nonneg_right (h T.pole x y) hp.le)) (by positivity)).trans_eq ?_
  ring

def diffLog (K : ℝ → X → X → ℝ) (t u : ℝ) (x y : X) :=
  4*t * log (K t x y) - 4*u * log (K u x y)

lemma diff_lipschitz (p : LaplaceData μ K) (D : RadialMetric R T) (ht : 0 < t) (hs : 0 < s) :
    ∃ C ≥ (0:ℝ), ∀ x y, |diffLog K t s T.pole x - diffLog K t s T.pole y| ≤ C * dist x y := by
  obtain ⟨A,hA,h₁⟩ := log_lipschitz p D ht
  obtain ⟨B,hB,h₂⟩ := log_lipschitz p D hs
  refine ⟨A+B,add_nonneg hA hB,fun x y => ?_⟩
  unfold diffLog
  rw [sub_sub_sub_comm,add_mul]
  exact (abs_sub _ _).trans (add_le_add (h₁ _ _) (h₂ _ _))

end Bridge
end
end PolarHeat
