/-
The Lie triple product of elementary matrices is the sum of the skew row and column actions.
-/
import PolarHeat.MatrixColumns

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

variable {p q l m : Fin 3 ⊕ Fin s}

theorem triple (p q l : Fin 3 ⊕ Fin s) (i j k : Fin 3) :
    M.jac (d.entry l k) (d.entry p i) (d.entry q j) =
      (if i = j then (if p = l then d.entry q k else 0) -
        (if q = l then d.entry p k else 0) else 0) +
      (if p = q then (if i = k then d.entry l j else 0) -
        (if j = k then d.entry l i else 0) else 0) := by
  change M.ad ⁅M.P (d.entry p i),M.P (d.entry q j)⁆ (d.entry l k) = _
  by_cases h : p = q
  · subst q;simp [d.columns]
  rw [if_neg h,add_zero]
  split
  next g =>
    have a := (d.bracket_rule h i j).same g
    by_cases u : p = l
    · subst l;rw [a.from_left,if_pos rfl,if_neg (Ne.symm h),sub_zero]
    rw [if_neg u]
    by_cases v : q = l
    · subst l;rw [a.from_right,if_pos rfl,zero_sub]
    rw [a.other (Ne.symm u) (Ne.symm v),if_neg v,sub_zero]
  next g => rw [(d.bracket_rule h i j).diff g,M.ad_zero]

end ShortBasis

end SymmetricPair
end
end PolarHeat
