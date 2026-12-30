/-
Two different shortest representatives occur on a single lift in the third weight class.
-/
import PolarHeat.CyclicThirdCell
import PolarHeat.SheetGeometry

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

theorem Frame.third_tie (h : Frame r e) {u : Fin n} (hij : i ≠ j)
    (hki : k ≠ i) (hkj : k ≠ j) (hui : u ≠ i) (huj : u ≠ j) (huk : u ≠ k) :
    ¬ Single (coroots e) (triangle e i j - (e i + e j + e k)) := by
  let x := triangle e i j - (e i + e j + e k)
  have hx : InCell (coroots e) x := h.third_cell hij hki hkj
  have hv : InCell (coroots e) (x - (e u - e k)) := by
    convert h.third_cell hij hui huj using 1
    unfold x
    abel
  have hn : Nearest (coroots e) x (e u - e k) := by
    refine ⟨coroot _ _ _,fun y hy => ?_⟩
    simpa using hv.2 _ ((coroots e).sub_mem hy (coroot e u k))
  intro hs
  have he := hs.unique hn hx
  have ht := h.length huk
  rw [he,norm_zero] at ht
  nlinarith [h.pos]

end
end PolarHeat.TypeA
