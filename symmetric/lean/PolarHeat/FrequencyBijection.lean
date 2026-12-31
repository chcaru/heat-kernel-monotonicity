/-
Enumerations by the curvature spectrum, with multiplicity, induce a root match on the full spaces.
-/
import PolarHeat.EveryFrequency
import PolarHeat.MatchedRoots

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section
namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H)

open Submodule Module
variable [FiniteDimensional ℝ T] {F : Submodule ℝ T} (f : M.Flat F)
    {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → PDE.Factor V}
    (A : V ≃ₗᵢ[ℝ] F)

omit [Fintype ι] in
theorem frequency_bijection (d : PDE.Simple Q) (n : ∀ i, (Q i).a ≠ 0)
    (c : ∀ a : V, a ≠ 0 →
      ((∃ z ∈ M.joint (square (F:=F) (π • A a)), z ≠ 0) ↔
        ∃ i, a = (Q i).a ∨ a = -(Q i).a))
    (r : ∀ i, (Q i).m =
      (finrank ℝ (M.joint (square (F:=F) (π • A (Q i).a))) : ℝ)) :
    Nonempty (JacobiFrame.RootMatch Q (M.roots f) A) := by
  choose j hj using fun i => (M.every_frequency f A (n i)).mp
    ((c _ (n i)).mpr ⟨i,.inl rfl⟩)
  have hi : Function.Injective j := by
    intro i k he
    have h := JacobiFrame.reverse_sign (hj i)
    rw [he] at h
    exact JacobiFrame.signs_unique d h (JacobiFrame.reverse_sign (hj k))
  have hs : Function.Surjective j := by
    intro k
    let a := A.symm (M.roots f k).a
    have ha : a ≠ 0 := (map_ne_zero_iff A.symm A.symm.injective).mpr (M.roots_ne f k)
    have hk : A a = (M.roots f k).a := A.apply_symm_apply _
    obtain ⟨i,he⟩ := (c a ha).mp ((M.every_frequency f A ha).mpr ⟨k,.inl hk⟩)
    exact ⟨i,JacobiFrame.signs_unique (M.simple f) (hj i)
      (JacobiFrame.reverse_sign (A:=A.symm) he)⟩
  refine ⟨⟨Equiv.ofBijective j ⟨hi,hs⟩,hj,fun i => ?_⟩⟩
  rw [r,M.squared_sign f A (hj i)]
  rfl

end SymmetricPair
end
end PolarHeat
