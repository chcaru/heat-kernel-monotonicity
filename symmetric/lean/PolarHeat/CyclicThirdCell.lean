/-
The third weight sheet at the triangle is exactly on a coroot wall.
-/
import PolarHeat.TypeACell
import PolarHeat.WeightTriangle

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

theorem Frame.third_cell (h : Frame r e) (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    InCell (coroots e) (triangle e i j - (e i + e j + e k)) := by
  let p := 1/(n:ℝ)
  let f (u : Fin n) := ((1-p)/2) * (if u = i then 1 else 0) +
    ((1+p)/2) * (if u = j then 1 else 0) + (if u = k then 1 else 0)
  have hf (u) : 0 ≤ f u ∧ f u ≤ 1 := by
    obtain ⟨hp,hu⟩ := h.reciprocals
    simp only [one_div] at hp hu
    by_cases hi : u = i
    · simp [f,hi,hij,hki.symm,p];constructor <;> linarith
    by_cases hj : u = j
    · simp [f,hj,hij.symm,hkj.symm,p];constructor <;> linarith
    simp [f,hi,hj];split <;> simp
  apply h.cell
  intro u v
  have he : ⟪root r e u v,triangle e i j - (e i + e j + e k)⟫ = f v - f u := by
    simp only [triangle,inner_sub_right,inner_add_right,real_inner_smul_right,h.root_value,f,p]
    ring
  rw [he]
  exact (sub_le_self _ (hf _).1).trans (hf _).2

end
end PolarHeat.TypeA
