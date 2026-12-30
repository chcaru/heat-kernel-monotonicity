/-
An infinitesimal rotation on coordinate rows, acting in every column.
-/
import PolarHeat.StabilizerDerivation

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

variable {ι κ : Type} {D : ι → κ → T} {p q l r : ι}

structure Turn (D : ι → κ → T) (p q : ι) (A : H →L[ℝ] H) : Prop where
  ne : p ≠ q
  mem : A ∈ M.k
  from_left : ∀ i, M.ad A (D p i) = D q i
  from_right : ∀ i, M.ad A (D q i) = -D p i
  other : ∀ {l}, l ≠ p → l ≠ q → ∀ i, M.ad A (D l i) = 0

lemma ad_neg (A : H →L[ℝ] H) (x : T) : M.ad (-A) x = - M.ad A x := by
  simp [ad_eq,Ring.lie_def,sub_eq_add_neg,add_comm]

variable {M}

lemma Turn.reverse (a : M.Turn D p q A) : M.Turn D q p (-A) := by
  refine ⟨a.ne.symm,M.k.neg_mem a.mem,fun i => ?_,fun i => ?_,fun {l} h g i => ?_⟩
  · rw [M.ad_neg,a.from_right,neg_neg]
  · rw [M.ad_neg,a.from_left]
  rw [M.ad_neg,a.other g h,neg_zero]

end SymmetricPair
end
end PolarHeat
