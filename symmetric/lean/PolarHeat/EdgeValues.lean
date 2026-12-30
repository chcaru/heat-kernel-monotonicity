/-
Exact vector and mixed-root formulas along the triple edge.
-/
import PolarHeat.MixedPolynomial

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

open Harmonic

lemma count_track (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k) (a : ℝ) :
    ∑ i : Fin (n+1), (if i ∈ ({0,j,k} : Finset _) then a else 1) = (n:ℝ)-2+3*a := by
  have ht (i : Fin (n+1)) :
      (if i ∈ ({0,j,k} : Finset _) then a else 1) =
        1 + (if i ∈ ({0,j,k} : Finset _) then a-1 else 0) := by split <;> ring
  simp_rw [ht,sum_add_distrib,← sum_filter]
  rw [show (univ.filter fun i => i ∈ ({0,j,k} : Finset _)) = {0,j,k} by ext;simp]
  simp [he,hj.symm,hk.symm]
  ring

lemma Chart.vector_track (h : Chart r f) (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k) (u : ℝ) :
    axesSum r f 1 (track f j k u) = (n:ℝ)-2+3*cos (2*π*u) := by
  simp only [axesSum,one_mul]
  change ∑ i, cosine r f (track f j k u) i = _
  simp only [h.cosine_track hj hk he,count_track hj hk he]

lemma Chart.mixed_track (h : Chart r f) (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k) (u : ℝ) :
    mixedSum r f (track f j k u) =
      3*cos (2*π*u)^2+3*((n:ℝ)-2)*cos (2*π*u)+((n:ℝ)-2)*(n-3)/2 := by
  have ht := mixed_poly (r := r) (f := f) (track f j k u)
  simp only [h.cosine_track hj hk he,ite_pow,one_pow,count_track hj hk he] at ht
  linear_combination ht/2

end
end PolarHeat.ClassicalType
