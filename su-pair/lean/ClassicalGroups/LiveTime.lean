/-
Joint continuity for the operator series and its time derivative on
the full companion algebra, including singular matrices.
-/
import ClassicalGroups.LiveBound

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar


open Family

variable {r : ℕ}

variable [NeZero r] (G : Family) {t : ℝ}

theorem uniform_series (i : ℕ) (ht : 0 < t) {B : ℝ} (hb : 0 ≤ B) :
    ∃ c : ℕ → ℝ, Summable c ∧ ∀ k s, t ≤ s → ∀ A : AlgebraOp r, ‖A‖ ≤ B →
      ‖liveCoeff G i s k • A^k‖ ≤ c k := by
  obtain ⟨c,hc,hh⟩ := G.uniform_weight i ht (show 0 ≤ B * 6 by positivity)
  refine ⟨c,hc,fun k s hs A hA => le_trans ?_ (hh k s hs)⟩
  rw [norm_smul,liveCoeff,norm_mul,Real.norm_of_nonneg (G.scale_pos _).le,mul_pow,
    mul_comm (_ * ‖_‖),← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul
    ((norm_pow_le A k).trans (pow_le_pow_left₀ (norm_nonneg _) hA _)) (G.scale_bound _)
    (G.scale_pos _).le (by positivity)) (norm_nonneg _)

theorem opSeries_time (i : ℕ) (ht : 0 < t) (A : AlgebraOp r) :
    HasDerivAt (fun s => seriesOp (liveCoeff G i s) A) (seriesOp (liveCoeff G (i+1) t) A) t := by
  obtain ⟨c,hc,hh⟩ := uniform_series (r := r) G (i+1) (half_pos ht) (norm_nonneg A)
  have hp : t ∈ Set.Ioi (t/2) := half_lt_self ht
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun k s => liveCoeff G i s k • A ^ k)
    (g' := fun k s => liveCoeff G (i+1) s k • A ^ k)
    hc isOpen_Ioi isPreconnected_Ioi (fun k s hs =>
      (((G.amplitude_time i k ((half_pos ht).trans hs)).const_mul (G.scale k))).smul_const (A^k))
    (fun k s hs => hh k s hs.le A le_rfl) hp (series_sum (G.scalar_rapid i ht) A) hp

theorem opSeries_joint (i : ℕ) (ht : 0 < t) (A : AlgebraOp r) :
    ContinuousAt (fun p : ℝ × AlgebraOp r => seriesOp (liveCoeff G i p.1) p.2) (t,A) := by
  let U := {p : ℝ × AlgebraOp r | t/2 < p.1 ∧ ‖p.2‖ < ‖A‖+1}
  have hu : IsOpen U := (isOpen_lt continuous_const continuous_fst).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  obtain ⟨c,hc,hh⟩ := uniform_series (r := r) G i (half_pos ht) (show 0 ≤ ‖A‖+1 by positivity)
  have he : ContinuousOn (fun p : ℝ × AlgebraOp r => seriesOp (liveCoeff G i p.1) p.2) U := by
    refine continuousOn_tsum (s := U) (f := fun k (p : ℝ × AlgebraOp r) => liveCoeff G i p.1 k • p.2 ^ k)
      (fun k p hp => ContinuousAt.continuousWithinAt ?_) hc (fun k p hp =>
        hh k p.1 hp.1.le p.2 hp.2.le)
    exact (continuousAt_const.mul
      ((G.amplitude_time i k ((half_pos ht).trans hp.1)).continuousAt.comp continuousAt_fst)).smul
        (continuousAt_snd.pow k)
  exact he.continuousAt (hu.mem_nhds ⟨half_lt_self ht,lt_add_one _⟩)

theorem live_joint (i : ℕ) (ht : 0 < t) (y : Coord r) :
    ContinuousAt (fun p : ℝ × Coord r => live G i p.1 p.2) (t,y) :=
  (opSeries_joint G i ht (companion y)).comp (x := (t,y))
    (f := fun p : ℝ × Coord r => (p.1,companion p.2))
    (continuousAt_fst.prodMk ((companion_smooth (r := r)).continuous.continuousAt.comp continuousAt_snd))
end Polar
end
end HeatKernel.ClassicalGroups
