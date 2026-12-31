/-
The list of nonzero joint eigencharacters is exhaustive, including frequencies which might coincide on a single geodesic.
-/
import PolarHeat.SquaredRootSpace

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

theorem every_frequency {a : V} (ha : a ≠ 0) :
    (∃ z ∈ M.joint (square (F:=F) (π • A a)), z ≠ 0) ↔
      ∃ i : M.Root F, A a = (M.roots f i).a ∨ A a = -(M.roots f i).a := by
  constructor
  · rintro ⟨z,hz,hn⟩
    have hp := square_ne (F:=F)
      (smul_ne_zero Real.pi_ne_zero ((map_ne_zero_iff A A.injective).mpr ha))
    have hi : M.joint (square (F:=F) (π • A a)) ≠ ⊥ := by
      intro he
      rw [he,Submodule.mem_bot] at hz
      exact hn hz
    let i : M.Root F := ⟨_,hp,hi⟩
    exact ⟨i,M.unsquare f A (i:=i) rfl⟩
  rintro ⟨i,hi⟩
  rw [M.squared_sign f A hi]
  exact M.witness i

end SymmetricPair
end
end PolarHeat
