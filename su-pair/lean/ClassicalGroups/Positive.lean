/-
Lower bounds at the constant and single-box terms in the Schur expansion.
-/
import ClassicalGroups.Synthesis

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

variable {r : ℕ} {A : ℕ → Fin r → ℝ} {x y : Coord r}

def positiveMinors (A : ℕ → Fin r → ℝ) :=
  ∀ K : Fin r → ℕ, StrictMono K → 0 < (Matrix.of (A ∘ K)).det

theorem synthTerm_perm (A : ℕ → Fin r → ℝ) (K : Fin r → ℕ) (σ : Equiv.Perm (Fin r))
    (x : Coord r) : synthTerm A (K ∘ σ) x = synthTerm A K x :=
  mixed_perm (basis x) A K σ

theorem positiveMinors.nn (h : positiveMinors A) (K : Fin r → ℕ) (hx : 0 ≤ x) :
    0 ≤ synthTerm A K x := by
  by_cases hk : Function.Injective K
  · rw [← synthTerm_perm A K (Tuple.sort K)]
    exact mul_nonneg (schur_nn (sort_strict hk) hx) (h _ (sort_strict hk)).le
  simp [synthTerm, det_repeated A hk]

theorem positiveMinors.mono (h : positiveMinors A) (K : Fin r → ℕ) (hx : 0 ≤ x) (he : x ≤ y) :
    synthTerm A K x ≤ synthTerm A K y := by
  by_cases hk : Function.Injective K
  · rw [← synthTerm_perm A K (Tuple.sort K), ← synthTerm_perm A K (Tuple.sort K) y]
    exact mul_le_mul_of_nonneg_right (schur_mono (sort_strict hk) hx he)
      (h _ (sort_strict hk)).le
  simp [synthTerm, det_repeated A hk]

theorem positiveMinors.lower (h : positiveMinors A) (ha : decay A) (hx : 0 ≤ x) :
    (Matrix.of (A ∘ Fin.val)).det ≤ r.factorial * synth A x := by
  apply ge_of_tendsto (ha.limit x)
  filter_upwards [eventually_ge_atTop r] with m hm
  rw [← one_mul (Matrix.of (A ∘ Fin.val)).det, ← schur_unit x]
  exact single_le_sum (f := fun K => synthTerm A K x) (fun K _ => h.nn _ hx)
    (mem_tuples.mpr fun i => mem_range.mpr (i.isLt.trans_le hm))

theorem positiveMinors.pos (h : positiveMinors A) (ha : decay A) (hx : 0 ≤ x) : 0 < synth A x :=
  pos_of_mul_pos_right ((h Fin.val (fun _ _ he => he)).trans_le (h.lower ha hx)) (by positivity)

theorem positiveMinors.gain {A : ℕ → Fin (r+1) → ℝ} {x y : Coord (r+1)}
    (h : positiveMinors A) (ha : decay A) (hx : 0 ≤ x) (he : x ≤ y) :
    (∑ i, (y i - x i)) * (Matrix.of (A ∘ oneBox)).det ≤
      (r+1).factorial * (synth A y - synth A x) := by
  rw [mul_sub]
  apply ge_of_tendsto ((ha.limit y).sub (ha.limit x))
  filter_upwards [eventually_gt_atTop (r+1)] with m hm
  simp only [← Finset.sum_sub_distrib]
  have hm' : oneBox ∈ tuples (r+1) (range m) :=
    mem_tuples.mpr fun i => mem_range.mpr ((oneBox_le i).trans_lt hm)
  have h' := single_le_sum (f := fun K => synthTerm A K y - synthTerm A K x)
    (fun K _ => sub_nonneg.mpr (h.mono K hx he)) hm'
  simpa only [synthTerm,schur_box,Finset.sum_sub_distrib,sub_mul] using h'
end
end HeatKernel.ClassicalGroups
