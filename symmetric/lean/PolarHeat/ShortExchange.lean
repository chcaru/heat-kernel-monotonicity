/-
A normalized long-root action exchanges a pair of short-root spaces.
-/
import PolarHeat.NormalizedStringSpin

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

structure Exchange (a b c : F) (u : T) : Prop where
  left : ∀ v ∈ M.rootSpace b, M.spin a u v ∈ M.rootSpace c
  right : ∀ v ∈ M.rootSpace c, M.spin a u v ∈ M.rootSpace b
  twice : ∀ v ∈ M.rootSpace b, M.spin a u (M.spin a u v) = -v
  reverse : ∀ v ∈ M.rootSpace c, M.spin a u (M.spin a u v) = -v

lemma Exchange.isometry {M : SymmetricPair T H} (e : M.Exchange a b c u)
    (_hv : v ∈ M.rootSpace b) (hw : w ∈ M.rootSpace b) :
    ⟪M.spin a u v,M.spin a u w⟫ = ⟪v,w⟫ := by
  have he := M.spin_skew a u v (M.spin a u w)
  rw [e.twice _ hw,inner_neg_right] at he
  linarith

lemma Exchange.symm {M : SymmetricPair T H} (e : M.Exchange a b c u) :
    M.Exchange a c b u := ⟨e.right,e.left,e.reverse,e.twice⟩

theorem spin_negate (a : F) (u v : T) : M.spin a (-u) v = - M.spin a u v := by
  apply M.inj
  simp only [map_neg,M.P_spin,gen,Bracket.neg_left,Bracket.neg_right]

end SymmetricPair
end
end PolarHeat
