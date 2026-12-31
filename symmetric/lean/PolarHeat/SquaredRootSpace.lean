/-
Joint eigenspaces depend only on the unsigned frequency, including the scaling by π.
-/
import PolarHeat.RootTransport
import PolarHeat.RootFrame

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

theorem squared (i : M.Root F) :
    square (F:=F) (M.weight f i) = i.1 := by
  funext p
  exact (M.weight_eq f i p.1 p.2).symm

theorem squared_sign {a : V} {i : M.Root F}
    (h : A a = (M.roots f i).a ∨ A a = -(M.roots f i).a) :
    square (F:=F) (π • A a) = i.1 := by
  rcases h with h | h
  · rw [h,M.normalization f,M.squared f]
  rw [h,smul_neg,M.normalization f,← M.squared f]
  funext p
  simp [square]

theorem unsquare {a : V} {i : M.Root F}
    (h : square (F:=F) (π • A a) = i.1) :
    A a = (M.roots f i).a ∨ A a = -(M.roots f i).a := by
  have hh := square_sign (M.weight_ne f i) (h.trans (M.squared f i).symm)
  rw [← M.normalization f i,← smul_neg] at hh
  rcases hh with h | h
  · exact .inl (smul_right_injective _ Real.pi_ne_zero h)
  exact .inr (smul_right_injective _ Real.pi_ne_zero h)

end SymmetricPair
end
end PolarHeat
