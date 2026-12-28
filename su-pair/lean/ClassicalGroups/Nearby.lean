/-
Uniform exclusion of three distinct coordinates and signs of the two within-block Hessians.
-/
import ClassicalGroups.SlopeSides

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}


variable {S : Finset (Fin n)} {F : Family n}

def Separated (F : Family n) (z : E n) : Prop :=
  ∀ i j k, Triple i j k → 0 < F.B i j k z

theorem separated (h : Turning F) : ∀ᶠ z in 𝓝 0, Separated F z := by
  unfold Separated
  simp only [Filter.eventually_all]
  intro i j k ht
  exact (F.B_smooth i j k).continuous.continuousAt.eventually (lt_mem_nhds
    (F.B_pos (by have := h.hn;omega) ht (h.cubic i j ht.ij)))

theorem Separated.two (he : Separated F z) (h : F.Critical z) (hi : z.2 i ≠ z.2 j)
    (k : Fin n) : z.2 k = z.2 i ∨ z.2 k = z.2 j := by
  by_cases hj : z.2 j = z.2 k
  · exact Or.inr hj.symm
  by_cases hk : z.2 i = z.2 k
  · exact Or.inl hk.symm
  have ht : Triple i j k :=
    ⟨ne_of_apply_ne _ hi,ne_of_apply_ne _ hj,ne_of_apply_ne _ hk⟩
  exact Or.inl (F.no_three ht h (he _ _ _ ht).ne' hi hj).symm

theorem Family.cross_zero (F : Family n) (h : F.Critical z) (hi : z.2 i ≠ z.2 j) :
    F.A i j z = 0 := by
  apply (mul_eq_zero.mp _).resolve_left (show gap i j z ≠ 0 from sub_ne_zero.mpr hi)
  rw [F.A_eq (ne_of_apply_ne _ hi),h i,h j,sub_zero]

theorem Separated.side (he : Separated F z) (hc : F.Critical z)
    (hij : i ≠ j) (h : z.2 i = z.2 j) (hk : z.2 i ≠ z.2 k) :
    0 < gap i k z * F.A i j z := by
  have hj : z.2 k ≠ z.2 j := by rw [← h];exact hk.symm
  have ht : Triple i j k := ⟨hij,ne_of_apply_ne _ hj.symm,ne_of_apply_ne _ hk⟩
  have hd := F.B_eq ht z
  rw [F.cross_zero hc hj,sub_zero] at hd
  rw [← hd,← mul_assoc,← sq]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hk)) (he i j k ht)

theorem Separated.inside (he : Separated F (atBlock S s r)) (hs : Small S)
    (hc : F.Critical (atBlock S s r)) (hr : r ≠ 0)
    (hi : i ∈ S) (hj : j ∈ S) (hij : i ≠ j) :
    0 < r * F.A i j (atBlock S s r) := by
  obtain ⟨_,k,hh⟩ := hs.cut
  have hk := hh.hj
  have hd := he.side (k := k) hc hij (by simp [block_val,hi,hj]) (by simp [block_val,hi,hk,hr])
  simpa [gap,block_val,hi,hk] using hd

theorem Separated.outside (he : Separated F (atBlock S s r)) (hs : Small S)
    (hc : F.Critical (atBlock S s r)) (hr : r ≠ 0)
    (hi : i ∉ S) (hj : j ∉ S) (hij : i ≠ j) :
    r * F.A i j (atBlock S s r) < 0 := by
  obtain ⟨k,_,hh⟩ := hs.cut
  have hk := hh.hi
  have hd := he.side (k := k) hc hij (by simp [block_val,hi,hj]) (by simp [block_val,hi,hk,hr.symm])
  simpa [gap,block_val,hi,hk] using hd
end
end HeatKernel.FirstFoot.Branches
