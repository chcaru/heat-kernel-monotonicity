/-
Equality of exponential chord lengths forces the two tangent generators to commute.
-/
import PolarHeat.ExponentialChord

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {v w : T} {y : F}

namespace Normal
variable {q} (d : q.Normal)
open Set

variable [CompactSpace X]
include d

theorem nonexpansive (v w : T) : dist (q.exp v) (q.exp w) ≤ ‖w-v‖ := by
  simpa using d.chord_le v (w-v)

theorem chord_equal (he : dist (q.exp v) (q.exp (v+w)) = ‖w‖) :
    Commute (M.P v) (M.P w) := by
  apply d.speed_equal
  have h (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      dist (q.exp v) (q.exp (v+t • w)) = t*‖w‖ := by
    have ha := d.chord_le v (t • w)
    have hb := d.nonexpansive (v+t • w) (v+w)
    rw [norm_smul,Real.norm_of_nonneg ht.1] at ha
    rw [add_sub_add_left_eq_sub,← one_smul ℝ w,smul_smul,mul_one,← sub_smul,
      norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ht.2),one_smul] at hb
    linarith [dist_triangle (q.exp v) (q.exp (v+t • w)) (q.exp (v+w))]
  have hl := (d.chord_limit v w 0).mono_left (nhdsGT_le_nhdsNE (0:ℝ))
  simp only [zero_smul,add_zero,zero_add] at hl
  have ht : Tendsto (fun r => dist (q.exp v) (q.exp (v+r • w))^2 / r^2)
      (𝓝[>] 0) (𝓝 (‖w‖^2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds zero_lt_one)] with r hr hr'
    have hp : 0 < r := hr
    rw [h r ⟨hp.le,le_of_lt hr'⟩,mul_pow,mul_div_cancel_left₀ _ (sq_pos_of_pos hp).ne']
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (tendsto_nhds_unique hl ht)

theorem commute_short (he : dist (q.exp v) (q.exp w) = ‖w-v‖) :
    Commute (M.P v) (M.P w) := by
  have hh := d.chord_equal (v := v) (w := w-v) (by simpa using he)
  simpa using hh.add_right (Commute.refl (M.P v))

end Normal
end Orbit
end SymmetricPair
end
end PolarHeat
