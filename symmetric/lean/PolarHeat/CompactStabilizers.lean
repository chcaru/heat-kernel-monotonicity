/-
Closed stabilizers of tangent vectors and endpoints.
-/
import PolarHeat.CompactIsotropy

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Set Module PolarQuotient

variable {M}
namespace Isotropy
variable (G : M.Isotropy)

theorem left (hu : U ∈ G.carrier) : star U*U = 1 := (M.unitary (G.subset hu).1).2

theorem right (hu : U ∈ G.carrier) : U*star U = 1 := (M.unitary (G.subset hu).1).1

theorem act_mul (hu : U ∈ G.carrier) (hv : V ∈ G.carrier) (v : T) :
    M.action (U*V) v = M.action U (M.action V v) := M.action_mul (G.subset hu) (G.subset hv) v

theorem undo (hu : U ∈ G.carrier) (v : T) :
    M.action (star U) (M.action U v) = v := by
  rw [← G.act_mul (G.inv hu) hu,G.left hu,M.action_one]

theorem redo (hu : U ∈ G.carrier) (v : T) :
    M.action U (M.action (star U) v) = v := by
  rw [← G.act_mul hu (G.inv hu),G.right hu,M.action_one]

def stabilizer (v : T) : M.Isotropy where
  carrier := {U | U ∈ G.carrier ∧ M.action U v = v}
  subset := fun _ h => G.subset h.1
  compact := G.compact.inter_right (isClosed_eq (M.continuous_action v) continuous_const)
  one := ⟨G.one,M.action_one v⟩
  mul := by
    rintro U V ⟨hu,hu'⟩ ⟨hv,hv'⟩
    exact ⟨G.mul hu hv,by rw [G.act_mul hu hv,hv',hu']⟩
  inv := by
    rintro U ⟨hu,he⟩
    exact ⟨G.inv hu,(congrArg (M.action (star U)) he).symm.trans (G.undo hu v)⟩

def fixing (y : H) : M.Isotropy where
  carrier := {U | U ∈ G.carrier ∧ U y = y}
  subset := fun _ h => G.subset h.1
  compact := G.compact.inter_right (isClosed_eq (by fun_prop) continuous_const)
  one := ⟨G.one,rfl⟩
  mul := by
    rintro U V ⟨hu,hu'⟩ ⟨hv,hv'⟩
    exact ⟨G.mul hu hv,by rw [mul_apply_eq_comp,hv',hu']⟩
  inv := by
    rintro U ⟨hu,he⟩
    exact ⟨G.inv hu,by rw [← he,← mul_apply_eq_comp,G.left hu,he];rfl⟩
end Isotropy
end SymmetricPair
end
end PolarHeat
