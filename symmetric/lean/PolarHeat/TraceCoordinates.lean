/-
Nonredundant upper triangular coordinates omit one diagonal entry.
-/
import PolarHeat.TraceFree

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {A B D : G} {i j a b : Nine} {M : Submodule ℝ G}

abbrev Entry := {p : Nine × Nine // p.1 ≤ p.2 ∧ p.2 ≠ 0}

def read : ↥zeroTrace →ₗ[ℝ] (Entry → ℝ) where
  toFun A p := A.val p.val.1 p.val.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem detects (ha : A ∈ zeroTrace) (hv : ∀ j, j ≠ 0 → A j j = 0) : A 0 0 = 0 := by
  have ht := (traceless.mp ha).2
  rw [trace, sum_eq_single 0] at ht
  · exact ht
  · exact fun j _ hj => hv j hj
  · simp

theorem read_injective : Function.Injective read := by
  rw [← LinearMap.ker_eq_bot]
  refine eq_bot_iff.mpr ?_
  intro B hb
  have h := LinearMap.mem_ker.mp hb
  have v : ∀ i j, i ≤ j → B.val i j = 0 := by
    intro i j hij
    by_cases e : j = 0
    · subst j
      have ei : i = 0 := le_antisymm hij (Fin.zero_le _)
      subst i
      exact detects B.property fun l hl => congrFun h ⟨(l,l),le_rfl,hl⟩
    exact congrFun h ⟨(i,j),hij,e⟩
  change B = 0
  apply Subtype.ext
  ext i j
  rcases le_total i j with e|e
  · exact v i j e
  · exact ((traceless.mp B.property).1.apply j i).trans (v j i e)

end
end PolarHeat.Grassmann
