/-
Newton identity for the mixed polynomial and the values of the cosines on the triple edge.
-/
import PolarHeat.MixedTerm
import PolarHeat.SignedTrack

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

lemma polynomial (a : Fin (n+1) → ℝ) :
    2*(∑ i,∑ j, if i < j then a i*a j else 0) = (∑ i,a i)^2 - ∑ i,a i^2 := by
  let b := fun i j => if i < j then a i*a j else 0
  have he (i j) : a i*a j = b i j + b j i + (if i = j then a i^2 else 0) := by
    rcases lt_trichotomy i j with e|rfl|e
    · simp [b,e,e.not_gt,e.ne]
    · simp [b,sq]
    simp [b,e,e.not_gt,e.ne',mul_comm]
  change 2*(∑ i,∑ j, b i j) = _
  rw [sq,sum_mul_sum]
  simp_rw [he,sum_add_distrib]
  rw [sum_comm (f := fun i j => b j i)]
  simp only [sum_ite_eq,mem_univ,ite_true,add_sub_cancel_right,two_mul]

lemma mixed_poly (x : V) :
    2*mixedSum r f x = (∑ i,cosine r f x i)^2 - ∑ i,cosine r f x i ^ 2 :=
  polynomial (cosine r f x)

lemma Chart.cosine_track (h : Chart r f) (hj : j ≠ 0) (hk : k ≠ 0) (he : j ≠ k)
    (i) (u : ℝ) : cosine r f (track f j k u) i =
      if i ∈ ({0,j,k} : Finset _) then cos (2*π*u) else 1 := by
  rw [cosine,h.track_entry]
  by_cases h₀ : i = 0
  · subst i
    simp only [if_neg hj.symm,if_neg hk.symm,add_zero,mem_insert,true_or,ite_true]
    rw [show 2*π*(1-u) = -(2*π*u)+2*π by ring,cos_add_two_pi,cos_neg]
  by_cases hi : i = j
  · simp [hi,hj,he]
  by_cases ht : i = k
  · simp [ht,hk,he.symm]
  simp [h₀,hi,ht]

end
end PolarHeat.ClassicalType
