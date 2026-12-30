/-
The logarithmic amplitude derivative at the type A foot, including its chord normalization.
-/
import PolarHeat.CyclicEdgeTotal

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {a b d k' : ℕ} {l : ℤ}

theorem Data.test_value (h : Data r m e R L) (hij : i ≠ j) {F : ℝ → ℝ}
    (hF : Function.Odd F) :
    let u := 1/((n:ℝ)-1)
    mass R (testAt F (point e i j) (direction e j)) =
      m * n * (((n:ℝ)-2) * F u - F (1-u)) := by
  have he : Function.Even (testAt F (point e i j) (direction e j)) := by
    intro x
    simp [testAt,hF _]
  have hz : testAt F (point e i j) (direction e j) 0 = 0 := by simp [testAt]
  have ht (k l) (hk : k ≠ j) (hl : l ≠ j) :
      testAt F (point e i j) (direction e j) (root r e k l) = 0 := by
    simp [testAt,direction,real_inner_smul_right,h.root_value,hk,hl]
  rw [h.roots _ he hz,star_sum _ he hz j ht,h.toFrame.test_value hij hF]
  ring

theorem Data.foot_value (h : Data r m e R L) (hij : i ≠ j) :
    let u := 1/((n:ℝ)-1)
    ampSlope R (point e i j) (direction e j) =
      m * n * (((n:ℝ)-2)*fSlope u - fSlope (1-u)) / 2 := by
  apply (eq_div_iff (by norm_num : (2:ℝ) ≠ 0)).mpr
  rw [mul_comm,slope_sum]
  exact h.test_value hij (F := fSlope) fSlope_neg

end
end PolarHeat.TypeA
