/-
The adjacent minor constructs the interlacing product used for the graph.
-/
import FirstFoot.SampleCoefficient
import FirstFoot.ContourPotential

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {slot : ℕ}

namespace Sampling

open IntegerLaw Laurent Contour RayCount

variable {n m r : ℕ} {b c T : ℝ} {P : ℤ → ℝ}

theorem field_centered (c : ℝ) (A : Deformation P) : Centered c (field c A.B) := by
  have h : Centered c (series c (twist A.B)) :=
    (centered_series (twist_sum A.summable.1) c).mpr (by simp [twist,A.zero])
  unfold Centered field
  simp only [Complex.neg_re,MeasureTheory.integral_neg]
  exact neg_eq_zero.mpr h

theorem field_rolls (c : ℝ) (B : ℤ → ℝ) : Rolls (field c B) := by
  intro z k
  rw [field,field,rolls_series _ _ _ k]

theorem interlacing (M : Motion n (slot+1)) (Y : Trajectory m) (Z : Trajectory r)
    (ht : 0 < T) (hn : m+r = 2*n) (A : Deformation (M.P ht))
    (hb : 0 < b) (hw : M.AdjacentMinor Y Z ht A.B b) :
    ∃ U : ℤ → ℝ, Gaps (M.chart.X T) U ∧ Splits U (M.first T) (field (M.first T) A.B) := by
  let c := M.first T
  have hx : Tails (M.chart.X T) := (M.chart_row T ht).summable_odds ht
  have hy : Tails (Y.X T) := (Y.row T ht).summable_odds ht
  have hz : Tails (Z.X T) := (Z.row T ht).summable_odds ht
  have hp : 0 < (hx.law c).mass 0 := (hx.active _).mass_zero
  have hh := coefficient_bracket (c := c) (b := b) hx hy hz (rapid A) hw
  obtain ⟨u,hu⟩ := opposite_multiplier hy hz (Y.row T ht) (Z.row T ht) hn c
    (b*(hx.law c).mass 0)
  exact from_bracket hx (M.chart_row T ht).toOrderedLift ht (entire (rapid A) c).neg
    (field_rolls c A.B) (field_centered c A)
    (fun x => (boundary A c x (.inl (Complex.ofReal_im x))).1)
    (fun x => (boundary A c _ (.inr (im x π))).1) hh
    (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hp).ne') hu
    (fun i => opposite_pos hy hz (mul_pos hb hp) c _)

end Sampling

end
end HeatKernel.FirstFoot
