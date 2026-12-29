/-
Varying one factor at a time produces genuine minimizing test segments.
-/
import PolarHeat.MetricProduct
import Mathlib.Logic.Function.Basic

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section


variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MetricSpace (X i)]
    {Y : Type*} [MetricSpace Y]

namespace MetricProduct

variable (P : MetricProduct Y X)

open scoped Classical in
def slice (y : Y) (i : ι) (x : X i) : Y :=
  P.e.symm (Function.update (P.e y) i x)

@[simp] theorem coordinate (y : Y) (i : ι) (x : X i) : P.e (P.slice y i x) i = x := by
  simp [slice]

theorem unchanged (y : Y) {i j : ι} (x : X i) (h : j ≠ i) :
    P.e (P.slice y i x) j = P.e y j := by simp [slice,h]

theorem slice_dist (y : Y) (i : ι) (x z : X i) :
    dist (P.slice y i x) (P.slice y i z) = dist x z := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [P.pythagoras,sum_eq_single i]
  · simp
  · intro j _ hj
    rw [P.unchanged _ _ hj,P.unchanged _ _ hj,dist_self]
    norm_num
  · simp

theorem lift (y : Y) (i : ι) {g : ℝ → X i} (hg : Segment g) :
    Segment (fun t => P.slice y i (g t)) := by
  intro a ha b hb
  simp only [P.slice_dist, hg _ ha _ hb]

theorem nontrivial {y z : Y} (h : 0 < dist y z) : ∃ i, 0 < dist (P.e y i) (P.e z i) := by
  by_contra! he
  have hh : P.e y = P.e z := funext fun i =>
    dist_eq_zero.mp ((he i).antisymm dist_nonneg)
  exact (dist_pos.mp h) (P.e.injective hh)

end MetricProduct
end
end PolarHeat
