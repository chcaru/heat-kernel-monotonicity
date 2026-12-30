/-
The triple edge stays minimizing for the half-spin extension near the metric foot.
-/
import PolarHeat.HalfCell
import PolarHeat.ExtensionMinimum

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

variable {u : ℝ}

def track (f : Fin (n+1) → V) (j k) (u : ℝ) := f 0 + u • direction f j k

namespace Chart
variable (h : Chart r f)
include h

lemma track_entry (j k i) (u : ℝ) : entry r f (track f j k u) i =
    (if i = 0 then 1-u else 0) + (if i = j then u else 0) + (if i = k then u else 0) := by
  simp only [track,direction,entry,inner_add_right,inner_neg_right,real_inner_smul_right,h.dual]
  split_ifs <;> ring

lemma track_sum (j k) (u : ℝ) : ∑ i, entry r f (track f j k u) i = 1+u := by
  simp [h.track_entry,sum_add_distrib]

lemma track_box (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k)
    (hu : u ∈ Set.Icc (0:ℝ) (1/2)) (i) : entry r f (track f j k u) i ∈ Set.Icc (0:ℝ) 1 := by
  rw [h.track_entry]
  obtain ⟨hl,hu⟩ := hu
  split_ifs <;> simp only [Set.mem_Icc] <;> grind

lemma strict_edge (hn : 5 ≤ n) (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k)
    (hu : u ∈ Set.Ico (0:ℝ) (1/2)) (hz : z ∈ half f) (ha : z ∉ cube f) :
    ‖track f j k u‖ < ‖track f j k u-z‖ := by
  apply lt_of_lt_of_le _ (h.half_test (h.track_box hj hk he ⟨hu.1,hu.2.le⟩) hz ha)
  apply (sq_lt_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← sub_pos,h.half_slack,h.track_sum]
  exact mul_pos h.positive (by linarith [hu.2,show (5:ℝ) ≤ n by exact_mod_cast hn])

lemma extended_edge (hn : 5 ≤ n) (hn' : Even (n+1)) (hj : j ≠ 0) (hk : k ≠ 0)
    (he : j ≠ k) (hu : u ∈ Set.Ico (0:ℝ) (1/2)) : InCell (extension f) (track f j k u) := by
  refine ⟨(extension f).zero_mem,fun z hz => ?_⟩
  rcases (h.two_cosets hn').mp hz with ha|ha
  · exact (h.edge_line hj hk he ⟨hu.1,hu.2.le⟩).2 z ha
  rw [sub_zero]
  apply (h.strict_edge hn hj hk he hu (extension_le f hz) ?_).le
  intro h₀
  exact h.halfSum_out (by simpa using (cube f).sub_mem h₀ (even_le f ha))

end Chart

end
end PolarHeat.ClassicalType
