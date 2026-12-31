/-
The unique index-two type A₃ lattice is a cube in the inverse coordinates.
-/
import PolarHeat.TetrahedronMap

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

open ClassicalType TypeA
variable {b : Fin 4 → V}

theorem degree_two (h : TypeA.Frame r b) (lo : coroots b ≤ L) (hi : L ≤ weights b) :
    TypeA.index b L = 2 ↔ L = cube (TypeA.axes b) := by
  have hc : DoubleCover (pairs b 0) (coroots b) :=
    ⟨le_sup_left,_,Submodule.mem_sup_right (Submodule.subset_span rfl),h.twice_ne,
      fun _ hz => ClassicalType.parity h.four_times hz⟩
  have hu : pairs b 0 ≤ weights b :=
    sup_le (lo.trans hi) (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
      ((weights b).smul_mem _ (weight b 0))))
  have hd := (double_index hc.1).mp hc
  rw [← h.pair_cube]
  exact ⟨fun e => (h.realize (by decide : 2 ∣ 4)).unique ⟨lo,hi,e⟩ ⟨hc.1,hu,hd⟩,
    fun e => e.symm ▸ hd⟩

def tripleCoords (r : ℝ) (b : Fin 4 → V) (x : V) : Space 3 :=
  WithLp.toLp 2 (entry r (TypeA.axes b) x)

def fourCoords (r : ℝ) (b : Fin 4 → V) (x : V) : Space 4 :=
  WithLp.toLp 2 (atIndex r b x)

theorem tetra_coordinates (h : TypeA.Frame r b) (x : V) :
    tetraIsometry (tripleCoords r b x) = fourCoords r b x := by
  have he : tripleCoords r b x = fromPlane (fourCoords r b x) := by
    ext i
    fin_cases i <;> simp [tripleCoords,fromPlane,fourCoords,TypeA.axes,entry,atIndex,
      rescale,smul_add,inner_add_left]
  rw [he]
  exact recovers (h.coord_sum x)
end
end PolarHeat.Enlarged
