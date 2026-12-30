/-
All elementary row rotations occur in the isotropy algebra, in every short multiplicity.
-/
import PolarHeat.RealMatrixBasis
import PolarHeat.CoordinateCommutator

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

theorem mixed_turn (i : Fin 3) (t : Fin s) :
    M.Turn d.entry (.inl i) (.inr t) (M.gen (X i) (f i t)) := by
  refine ⟨by simp,M.gen_mem ..,fun j => ?_,fun j => ?_,?_⟩
  · change M.spin (X i) (f i t) (d.core i j) = f j t
    rw [d.spin_core,if_pos rfl]
  · change M.spin (X i) (f i t) (f j t) = -d.core i j
    rw [d.spin_short,if_pos rfl]
  rintro (k|p) h g j
  · change M.spin (X i) (f i t) (d.core k j) = 0
    rw [d.spin_core,if_neg (fun he => h (congrArg _ he.symm))]
  change M.spin (X i) (f i t) (f j p) = 0
  rw [d.spin_short,if_neg (fun he => g (congrArg _ he.symm))]

theorem row_turn {p q : Fin 3 ⊕ Fin s} (h : p ≠ q) :
    ∃ A, M.Turn d.entry p q A := by
  rcases p with i|t <;> rcases q with j|u
  · exact ⟨_,(d.mixed_turn i d.slot).chain (d.mixed_turn j d.slot).reverse h⟩
  · exact ⟨_,d.mixed_turn i u⟩
  · exact ⟨_,(d.mixed_turn j t).reverse⟩
  exact ⟨_,(d.mixed_turn 0 t).reverse.chain (d.mixed_turn 0 u) h⟩

end ShortBasis

end SymmetricPair
end
end PolarHeat
