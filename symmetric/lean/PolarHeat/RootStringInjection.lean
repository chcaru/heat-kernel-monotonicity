/-
The action of a mixed root space on a fixed nonzero short vector is injective.
-/
import PolarHeat.AxisString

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

namespace StringStep
variable {M} (r : M.StringStep a b) (h : M.Flat F)
include r h

omit h in
def intoMap (hv : v ∈ M.rootSpace b) : M.rootSpace a →ₗ[ℝ] M.rootSpace (a-b) :=
  ((M.swing a v).comp (M.rootSpace a).subtype).codRestrict _
    (fun u => r.into u.property hv)

theorem injects (hv : v ∈ M.rootSpace b) (hn : v ≠ 0) :
    Function.Injective (r.intoMap hv) := by
  rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
  intro u hu
  by_contra he
  exact r.nonzero h u.property hv (fun e => he (Subtype.ext e)) hn (congrArg Subtype.val hu)

variable [FiniteDimensional ℝ T]

theorem dimension (hb : 0 < finrank ℝ (M.rootSpace b)) :
    finrank ℝ (M.rootSpace a) ≤ finrank ℝ (M.rootSpace (a-b)) := by
  obtain ⟨v,hv,hn⟩ := root_vector _ hb
  exact LinearMap.finrank_le_finrank_of_injective (r.injects h hv hn)

end StringStep
end SymmetricPair
end
end PolarHeat
