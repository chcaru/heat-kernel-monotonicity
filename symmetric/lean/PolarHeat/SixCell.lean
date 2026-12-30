/-
The order-three test lies in the minimizing cell and has the asserted triple frequencies.
-/
import PolarHeat.SixCoordinates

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

open Harmonic Spacing

namespace Six

variable {v : Fin 6 → V} (h : Frame r v)
include h

lemma cell (lo : coroots v ≤ L) (hi : L ≤ weights v) (hd : index v L = 3) :
    InCell L (assemble v values) := by
  have he : atIndex r v (assemble v values) = values := funext (h.coordinates centered)
  rw [h.sorted_cell lo hi (he.symm ▸ sorted),he,hd]
  constructor
  · have hb : digits ⊥ = 3 := by decide
    have ht : digits ⊤ = -3 := by decide
    norm_num [values,hb,ht]
  intro b hb hc
  norm_num
  exact (sums b hb hc).le

lemma eval (s : Finset (Fin 6)) :
    ⟪omega r v s,assemble v values⟫ = (total s:ℝ)/6 := by
  have he (i) : ⟪rescale r (v i),assemble v values⟫ = values i := h.coordinates centered i
  rw [omega,vertex,rescale,Finset.smul_sum,sum_inner]
  unfold rescale at he
  simp only [he,total,values,Int.cast_sum,sum_div]

end Six
end
end PolarHeat.TypeA
