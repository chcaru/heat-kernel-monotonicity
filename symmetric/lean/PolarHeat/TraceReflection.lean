/-
Two coordinate reflections isolate the symmetric pair of off-diagonal entries.
-/
import PolarHeat.TraceFree

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {A B D : G} {i j a b : Nine} {M : Submodule ℝ G}

def off (i j : Nine) : G := Matrix.single i j 1 + Matrix.single j i 1

def mask (i : Nine) (A : G) := (1/2:ℝ) • (A - turn (reflect i) A)

theorem mask_entry (i a b : Nine) (A : G) :
    mask i A a b = if (i = a ∧ i ≠ b) ∨ (i = b ∧ i ≠ a) then A a b else 0 := by
  simp only [mask,turn,reflect,diagonal_transpose,Matrix.smul_apply,
    Matrix.sub_apply,mul_diagonal,diagonal_mul,smul_eq_mul]
  split_ifs <;> first | ring1 | tauto

theorem masked (h : A.IsSymm) (e : i ≠ j) :
    mask i (mask j A) = A i j • off i j := by
  ext a b
  simp only [mask_entry, off,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.single_apply]
  by_cases hi : i = a ∧ j = b
  · obtain ⟨rfl,rfl⟩ := hi
    simp [e,e.symm]
  by_cases hj : j = a ∧ i = b
  · obtain ⟨rfl,rfl⟩ := hj
    simp [e,e.symm,h.apply i j]
  rw [if_neg hi,if_neg hj,add_zero,mul_zero]
  split_ifs <;> first | rfl | grind

theorem Closed.off_entry (h : Closed M) (ha : A ∈ M) (e : i ≠ j) (hn : A i j ≠ 0) :
    off i j ∈ M := by
  have hm : ∀ B ∈ M, ∀ k, mask k B ∈ M := fun B hb k =>
    M.smul_mem _ (M.sub_mem hb (h.orthogonal (reflection k) hb))
  have hs := M.smul_mem (A i j)⁻¹ (hm _ (hm _ ha j) i)
  rwa [masked (traceless.mp (h.1 ha)).1 e, inv_smul_smul₀ hn] at hs

end
end PolarHeat.Grassmann
