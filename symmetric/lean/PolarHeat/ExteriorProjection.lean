/-
A nonzero exterior coefficient gives its coordinate vector in every invariant subspace.
-/
import PolarHeat.ExteriorFlips

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {M : Submodule ℝ (J → ℝ)} {v : J → ℝ} {D : G} {S T : J}

theorem Stable.mask (h : Stable M) (hv : v ∈ M) (s : Finset Nine) :
    (fun S : J => if s ⊆ S.val then v S else 0) ∈ M := by
  induction s using Finset.induction_on with
  | empty => simpa using hv
  | @insert i s _ ih =>
    have e := M.smul_mem (1/2:ℝ) (M.sub_mem ih (h.orthogonal (reflection i) ih))
    convert e using 1
    ext S
    simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,sign_action, insert_subset_iff]
    split_ifs <;> first | ring1 | tauto

theorem Stable.single (h : Stable M) (hv : v ∈ M) (hs : v S ≠ 0) :
    Pi.single S 1 ∈ M := by
  convert M.smul_mem (v S)⁻¹ (h.mask hv S.val) using 1
  ext T
  rw [Pi.single_apply,Pi.smul_apply,smul_eq_mul]
  by_cases e : T = S
  · subst T; simp [hs]
  have n : ¬ S.val ⊆ T.val :=
    fun u => e (Subtype.ext (eq_of_subset_of_card_le u (by simp [size])).symm)
  simp [n,e]

end
end PolarHeat.Grassmann
