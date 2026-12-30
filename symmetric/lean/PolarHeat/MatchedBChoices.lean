/-
Exhaustion of the multiplicity possibilities by integrality and the rotation bounds.
-/
import PolarHeat.MatchedBRange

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

open PDE Real
variable [FiniteDimensional ℝ T] (h : M.Flat F)
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ι : Type} [Fintype ι] {Q : ι → Factor W} {A : W ≃ₗᵢ[ℝ] F}
    (d : Simple Q) (g : JacobiFrame.RootMatch Q (M.roots h) A)

variable {ρ m s : ℝ} {f : Fin (2+1) → W}

open ClassicalType
include d g

theorem B_choices (a : Family ρ s 0 m f Q) (hs : 0 < s) :
    (m = 1 ∧ ∃ n : ℕ, 0 < n ∧ (n:ℝ) = s) ∨ (m = 2 ∧ s = 2) := by
  obtain ⟨ha,hb,n,hn,he⟩ := M.B_range h d g a hs
  rcases ha.eq_or_lt with ht | ht
  · have hu : n ≤ 2 := by exact_mod_cast (he.trans ht.symm).le.trans (hb ht)
    rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl <;> norm_num at he
    · exact .inl ⟨ht.trans he.symm,1,by decide,by simpa using he⟩
    exact .inr ⟨ht.trans he.symm,he.symm⟩
  exact .inl ⟨M.B_larger h d g a ht,n,hn,he⟩

end SymmetricPair
end
end PolarHeat
