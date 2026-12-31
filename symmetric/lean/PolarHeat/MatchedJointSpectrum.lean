/-
Converse to recovery of the roots, including the dimension of every joint eigenspace.
-/
import PolarHeat.FrequencyBijection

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

variable (r : JacobiFrame.RootMatch Q (M.roots f) A)

include r
omit [Fintype ι] in
theorem matched_joint (a : V) (ha : a ≠ 0) :
    (∃ z ∈ M.joint (square (F:=F) (π • A a)), z ≠ 0) ↔
      ∃ i, a = (Q i).a ∨ a = -(Q i).a := by
  rw [M.every_frequency f A ha]
  constructor
  · rintro ⟨j,hj⟩
    obtain ⟨i,rfl⟩ := r.index.surjective j
    refine ⟨i,?_⟩
    rw [← A.injective.eq_iff (a:=a) (b:=(Q i).a),
      ← A.injective.eq_iff (a:=a) (b:=-(Q i).a),map_neg]
    rcases r.sign i with he|he
    · rwa [he]
    rw [he,neg_neg]
    exact hj.symm
  rintro ⟨i,h|h⟩
  · exact ⟨r.index i, h ▸ r.sign i⟩
  refine ⟨r.index i,?_⟩
  rw [h,map_neg]
  rcases r.sign i with he | he
  · exact Or.inr (by rw [he])
  exact Or.inl (by rw [he,neg_neg])

omit [Fintype ι] in
theorem matched_rank (i : ι) :
    (Q i).m = (finrank ℝ (M.joint (square (F:=F) (π • A (Q i).a))) : ℝ) := by
  rw [r.mult,M.squared_sign f A (r.sign i)]
  rfl

end SymmetricPair
end
end PolarHeat
