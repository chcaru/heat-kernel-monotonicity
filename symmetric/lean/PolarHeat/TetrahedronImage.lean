/-
Exact image of the integral grid under the half-sign isometry.
-/
import PolarHeat.TetrahedronPeriods
import PolarHeat.DoubleRotation

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

open ClassicalType TypeA
variable {b : Fin 4 → V}

def integralGrid (d : ℕ) : Set (Space d) := {x | ∀ i, ∃ n : ℤ, x i = n}

lemma triple_onto (h : TypeA.Frame r b) : Function.Surjective (tripleCoords r b) := by
  intro y
  let c := TypeA.axes b
  have hh : Chart r c := ⟨h.square,h.space_axes⟩
  refine ⟨∑ i, y i • c i,?_⟩
  ext j
  change entry r c (∑ i, y i • c i) j = y j
  rw [entry,inner_sum]
  simp [real_inner_smul_right,hh.dual]

theorem tetra_lattice (h : TypeA.Frame r b) (lo : coroots b ≤ L) (hi : L ≤ weights b)
    (hd : TypeA.index b L = 2) :
    fourCoords r b '' (L : Set V) = tetraIsometry '' integralGrid 3 := by
  have hc : Chart r (TypeA.axes b) := ⟨h.square,h.space_axes⟩
  rw [(degree_two h lo hi).mp hd]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨tripleCoords r b x,hc.cube_entry hx,tetra_coordinates h x⟩
  rintro ⟨w,hw,rfl⟩
  obtain ⟨x,rfl⟩ := triple_onto h w
  exact ⟨_,hc.cube_of hw,(tetra_coordinates h x).symm⟩
end
end PolarHeat.Enlarged
