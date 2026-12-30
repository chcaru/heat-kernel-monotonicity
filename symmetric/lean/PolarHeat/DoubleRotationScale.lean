/-
Squaring the map, with the exact squared metric scale.
-/
import PolarHeat.DoubleRotation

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

open scoped ContDiff

variable {b : Fin 4 → V}
namespace Chart

theorem double_square (h : Chart r b) (x : V) :
    doubleRotation r b (doubleRotation r b x) = (2:ℝ) • x := by
  have he (i) : doubleRotation r b (blocks b i) = (2:ℝ) • b i := by
    fin_cases i <;> simp [blocks, map_add,map_sub,h.double_axis] <;> module
  calc
    _ = doubleRotation r b (∑ i, entry r b x i • blocks b i) := rfl
    _ = (2:ℝ) • (∑ i, entry r b x i • b i) := by
      rw [map_sum, smul_sum]
      exact sum_congr rfl fun i _ => by rw [map_smul,he,smul_comm]
    _ = _ := by rw [h.rebuild]

theorem double_scale (h : Chart r b) (x : V) :
    ‖doubleRotation r b x‖^2 = 2 * ‖x‖^2 := by
  rw [h.squares, h.squares x,Fin.sum_univ_four,Fin.sum_univ_four]
  have he (j) :
      entry r b (doubleRotation r b x) j =
        ∑ i, entry r b x i * ⟪rescale r (b j),blocks b i⟫ := by
    rw [entry]
    simp [doubleRotation,inner_sum,real_inner_smul_right]
  simp only [he]
  rw [Fin.sum_univ_four,Fin.sum_univ_four,Fin.sum_univ_four,Fin.sum_univ_four]
  simp (config := {decide := true}) [blocks,inner_add_right,inner_sub_right,h.dual]
  ring

end Chart
end
end PolarHeat.ClassicalType
