/-
Every global form of restricted type D₄ has a positive presentation.
-/
import PolarHeat.BlockRoots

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

open Four

variable {b : Fin 4 → V} {T : V ≃ₗᵢ[ℝ] V} {u v w A B C D : V}


lemma OrbitD.even_positive (h : OrbitD r m b R) (hf : Chart r b) (hm : 0 ≤ m) :
    PositiveForm R (even b) := by
  rw [grid_eq,dual_grid]
  refine PositiveForm.four _ _ _ _ (2*r) (block_quad hf.quad)
    (axes_span_of (space_blocks hf.spans)) ⟨0,m,le_rfl,hm,?_⟩
  intro g hg
  rw [h _ hg,zero_mul,zero_add]
  congr 1
  change _ = long (rescale (2*r) (b 0+b 1)) (rescale (2*r) (b 0-b 1))
    (rescale (2*r) (b 2+b 3)) (rescale (2*r) (b 2-b 3)) g
  rw [scaled_plus,scaled_minus,scaled_plus,scaled_minus,switch_rows]

theorem Data.all_D4 (h : Data r 0 0 m b R L) : PositiveForm R L := by
  have ho := orbit_iff.mpr h.rows
  rcases period_cases h.lo h.hi with rfl|rfl|rfl|rfl|rfl
  · exact ho.even_positive h.toChart h.middle.le
  · exact ho.box h.toChart h.middle.le
  · exact ho.dual_positive h.toChart h.middle.le
  · exact ho.spin_positive h.toChart h.middle.le
  exact ho.other_positive h.toChart h.middle.le
end
end PolarHeat.ClassicalType
