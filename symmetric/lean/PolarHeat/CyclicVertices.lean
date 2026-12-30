/-
The index determines the period lattice and exactly which vertex inequalities enter.
-/
import PolarHeat.CyclicDegree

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
namespace Frame
variable (h : Frame r e)
include h

variable (lo : coroots e ≤ L) (hi : L ≤ weights e)
include lo hi

theorem index_dvd : index e L ∣ n := by
  let i : Fin n := ⟨0,by have := h.rank; omega⟩
  exact ⟨_,by rw [mul_comm]; exact (h.steps lo hi i).symm⟩

theorem unique_index {M : Submodule ℤ V} (hm : coroots e ≤ M) (hu : M ≤ weights e)
    (he : index e L = index e M) : L = M := by
  let i : Fin n := ⟨0,by have := h.rank; omega⟩
  ext x
  rw [classify lo hi i,classify hm hu i,h.periods lo hi,h.periods hm hu,he]

theorem extra :
    vertex e s ∈ L ↔ n / index e L ∣ s.card := by
  let i : Fin n := ⟨0,by have := h.rank; omega⟩
  rw [← h.periods lo hi i,← Int.natCast_dvd_natCast,stride_dvd]
  have hc := lo (vertex_class e i s)
  exact ⟨fun hv => by simpa using L.add_mem hc hv,
    fun hv => by simpa using L.sub_mem hv hc⟩

omit lo hi in
lemma vertex_bound (x : V) (s : Finset (Fin n)) :
    2 * ⟪x,vertex e s⟫ ≤ ‖vertex e s‖^2 ↔
      (∑ i ∈ s, atIndex r e x i) ≤ (s.card:ℝ)*(n-s.card)/(2*n) := by
  rw [h.norm,real_inner_comm,vertex,sum_inner]
  simp only [h.value,← mul_sum]
  have hp := h.pos
  have hn := h.size
  field_simp

end Frame
end
end PolarHeat.TypeA
