/-
The explicit A₃ isometry has the four half-sign rows with an even number of minus signs.
-/
import PolarHeat.PairRoots
import PolarHeat.CyclicListed
import PolarHeat.CyclicExistence
import PolarHeat.SignedWeights
import Mathlib.Analysis.InnerProductSpace.PiL2

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

open ClassicalType TypeA
variable {b : Fin 4 → V}
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def tetra (x : Space 3) : Space 4 := WithLp.toLp 2
  ![(x 0+x 1+x 2)/2,(x 0-x 1-x 2)/2,(-x 0+x 1-x 2)/2,(-x 0-x 1+x 2)/2]

def tetraIsometry : Space 3 →ₗᵢ[ℝ] Space 4 where
  toFun := tetra
  map_add' x y := by
    ext i
    fin_cases i <;> simp [tetra] <;> ring
  map_smul' t x := by
    ext i
    fin_cases i <;> simp [tetra] <;> ring
  norm_map' x := by
    change ‖tetra x‖ = ‖x‖
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    congr 1
    simp [Fin.sum_univ_four,Fin.sum_univ_three,tetra,Real.norm_eq_abs]
    ring

def fromPlane (x : Space 4) : Space 3 := WithLp.toLp 2
  ![x 0+x 1,x 0+x 2,x 0+x 3]

theorem recovers {y : Space 4} (h : ∑ i, y i = 0) : tetra (fromPlane y) = y := by
  rw [Fin.sum_univ_four] at h
  ext i
  fin_cases i <;> simp [tetra,fromPlane] <;> linarith

theorem range_tetra : Set.range tetraIsometry = {y | ∑ i, y i = 0} := by
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    change ∑ i, tetra x i = 0
    simp [Fin.sum_univ_four,tetra]
    ring
  intro hy
  exact ⟨fromPlane y,recovers hy⟩
end
end PolarHeat.Enlarged
