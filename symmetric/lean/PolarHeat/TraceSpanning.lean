/-
Decompose a symmetric matrix as a sum of coordinate pairs with the trace part removed.
-/
import PolarHeat.TraceWitness

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {A B D : G} {i j a b : Nine} {M : Submodule ℝ G}

def basic (i j : Nine) : G := off i j - if i = j then off 0 0 else 0

theorem Closed.basic_mem (h : Closed M) (hn : M ≠ ⊥) (i j : Nine) : basic i j ∈ M := by
  obtain ⟨ho,hc⟩ := h.full_basis hn
  unfold basic
  split_ifs with e
  · subst j
    have ht : off i i - off 0 0 = Grassmann.contrast i 0 + Grassmann.contrast i 0 := by
      unfold off Grassmann.contrast
      abel
    rw [ht]
    exact M.add_mem (hc _ _) (hc _ _)
  · rw [sub_zero]; exact ho i j e

theorem basic_sum (ha : A ∈ zeroTrace) : ∑ i, ∑ j, A i j • basic i j = A + A := by
  obtain ⟨hs,ht⟩ := traceless.mp ha
  simp only [basic,smul_sub,smul_ite,smul_zero,Finset.sum_sub_distrib,Finset.sum_ite_eq,
    mem_univ,if_true]
  change _ - ∑ i, A i i • off 0 0 = _
  rw [← Finset.sum_smul, show ∑ i, A i i = 0 from ht,zero_smul,sub_zero]
  ext a b
  simp [off,Matrix.sum_apply,Matrix.single_apply,Finset.sum_add_distrib,ite_and,hs.apply a b]

end
end PolarHeat.Grassmann
