/-
Diagonal rotation periods in any ambient dimension are exactly the integral even-sum lattice.
-/
import PolarHeat.GrassmannAxisOverlap
import PolarHeat.GrassmannLattice

open Filter Matrix
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open CartanMatrix MatrixFlow

namespace ThreePlane

variable {ι : Type} [Fintype ι] [DecidableEq ι]

variable {s : ℕ}

open Real ClassicalType

lemma axis_return (s : ℕ) (z : Fin 3 → ℝ) :
    Same (first s) (point (axes s z)) ↔
      (∀ i, sin (z i) = 0) ∧ ∏ i, cos (z i) = 1 := by
  rw [Same,eq_comm,axes_zero,overlap,det_diagonal]

theorem periods (s : ℕ) {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : Fin (2+1) → V} {r : ℝ} (h : Chart r f) (x : V) :
    Same (first s) (point (axes s (fun i => π * entry r f x i))) ↔ x ∈ even f := by
  have he := Grassmann.periods (v := x) (w := 0) h
  rw [sub_zero,Grassmann.aligned_iff] at he
  rw [← he,axis_return]
  have hs : Grassmann.aligned (entry r f x) (entry r f 0) ↔
      ∀ i, sin (π * entry r f x i) = 0 := by simp [Grassmann.aligned,entry]
  rw [← hs]
  refine and_congr_right fun ha => ?_
  have ht := ha.parity
  rw [Grassmann.overlap,det_diagonal] at ht
  simpa [entry] using ht

end ThreePlane
end
end PolarHeat
