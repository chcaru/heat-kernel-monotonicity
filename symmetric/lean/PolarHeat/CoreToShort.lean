/-
The reverse rotation from an axis row to a short row.
-/
import PolarHeat.ShortToCore
import PolarHeat.ShortLongZero

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

variable {r : ℝ} {s : ℕ} {X : Fin 3 → F} {i j k : Fin 3}

namespace ShortBasis
variable {M} {f : Fin 3 → Fin s → T} (d : M.ShortBasis X r s f)
include d

variable [FiniteDimensional ℝ T]

lemma spin_core (k i j : Fin 3) (t : Fin s) :
    M.spin (X k) (f k t) (d.core i j) = if k = i then f j t else 0 := by
  by_cases e : i = j
  · subst j;rw [d.spin_diag]
  obtain ⟨u,v,l⟩ := d.align e
  rw [d.core_split l,map_smul,map_add]
  by_cases h : k = i
  · subst k
    rw [d.plus_left l,d.minus_left l,if_pos rfl]
    module
  rw [if_neg h]
  by_cases g : k = j
  · subst k
    rw [d.plus_right l,d.minus_right l,add_neg_cancel,smul_zero]
  rw [d.plus_third l h g,d.minus_third l h g,zero_add,smul_zero]

end ShortBasis

end SymmetricPair
end
end PolarHeat
