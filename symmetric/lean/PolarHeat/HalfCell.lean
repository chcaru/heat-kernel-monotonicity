/-
A nearest-half comparison with exact slack on the positive unit box.
-/
import PolarHeat.SpinExtension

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

namespace Chart
variable (h : Chart r f)
include h

lemma unit_cell (hx : ∀ i, |entry r f x i| ≤ 1/2) : InCell (cube f) x := by
  rw [cell_iff]
  intro z hz
  rw [h.pairing,h.squares,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ h.positive.le
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  obtain ⟨k,hk⟩ := h.cube_entry hz i
  rw [hk]
  obtain ⟨hl,hu⟩ := abs_le.mp (hx i)
  rcases lt_trichotomy k 0 with he|he|he
  · have ht : (k:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt he
    nlinarith
  · simp [he]
  have ht : (1:ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt he
  nlinarith

lemma half_slack (x : V) : ‖x-halfSum f‖^2 - ‖x‖^2 =
    r * (((n:ℝ)+1)/4 - ∑ i, entry r f x i) := by
  rw [norm_sub_sq_real,h.squares (halfSum f),h.pairing x (halfSum f)]
  simp only [h.at_halfSum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← sum_mul]
  push_cast
  ring

lemma half_test (hx : ∀ i, entry r f x i ∈ Set.Icc (0:ℝ) 1)
    (hz : z ∈ half f) (hn : z ∉ cube f) :
    ‖x-halfSum f‖ ≤ ‖x-z‖ := by
  have hu : InCell (cube f) (x-halfSum f) := by
    apply h.unit_cell
    intro i
    rw [entry,inner_sub_right]
    change |entry r f x i - entry r f (halfSum f) i| ≤ _
    rw [h.at_halfSum]
    exact abs_le.mpr ⟨by linarith [(hx i).1],by linarith [(hx i).2]⟩
  simpa [halfSum] using hu.2 _ (half_cases hz hn)

lemma two_cells (hx : ∀ i, entry r f x i ∈ Set.Icc (0:ℝ) (1/2))
    (he : ∑ i, entry r f x i = ((n:ℝ)+1)/4) :
    InCell (half f) x ∧ Nearest (half f) x (halfSum f) := by
  have ht := h.half_slack x
  rw [he,sub_self,mul_zero] at ht
  have hh := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (sub_eq_zero.mp ht)
  have ha := h.unit_cell (x := x) fun i =>
    by rw [abs_of_nonneg (hx i).1];exact (hx i).2
  have hb : InCell (half f) x := by
    refine ⟨(half f).zero_mem,fun z hz => ?_⟩
    by_cases hn : z ∈ cube f
    · exact ha.2 z hn
    rw [sub_zero,← hh]
    exact h.half_test (fun i => ⟨(hx i).1,by linarith [(hx i).2]⟩) hz hn
  refine ⟨hb,Submodule.mem_sup_right (Submodule.subset_span rfl),fun z hz => ?_⟩
  simpa [hh] using hb.2 z hz

end Chart

end
end PolarHeat.ClassicalType
