/-
The common odd space at the pole and an endpoint is a polar slice under the connected stabilizer.
-/
import PolarHeat.PolarSlice
import PolarHeat.EndpointSymmetry
import PolarHeat.FlatPeriods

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
namespace Slice
variable {F : Submodule ℝ T} {y : H} (s : M.Slice F y)

def endpoint (h : M.Flat F) (a : F) : M.Slice F (M.point a) where
  group := M.fullK.component.atPoint (M.point a)
  conn := (M.fullK.component.fixing (M.point a)).conn
  fixes _ hu := (M.fullK.component.point hu).2
  space := {
    carrier := {v | conj (M.travel a) M.S * M.P v = -(M.P v * conj (M.travel a) M.S)}
    zero_mem' := by simp
    add_mem' := by
      intro v w hv hw
      rw [mem_setOf_eq,map_add,mul_add,add_mul,hv,hw,neg_add]
    smul_mem' := by
      intro t v hv
      rw [mem_setOf_eq,map_smul,mul_smul_comm,smul_mul_assoc,hv,smul_neg] }
  axis := fun v hv => M.odd_along (M.travel_mem a) (M.travel_commute (h.abelian _ a.2 _ hv))
  stable := by
    intro U hu v hv
    have hU := M.fullK.component.point hu
    have h₁ := M.fullK.component.subset hU.1
    have he : conj U (conj (M.travel a) M.S) = conj (M.travel a) M.S := by
      rw [← conj_mul]
      exact M.same_symmetry (M.mul h₁.1 (M.travel_mem a)) (M.travel_mem a) hU.2
    change conj (M.travel a) M.S * M.P v = -(M.P v * conj (M.travel a) M.S) at hv
    change conj (M.travel a) M.S * M.P (M.action U v) =
      -(M.P (M.action U v) * conj (M.travel a) M.S)
    have hh := congrArg (conj U) hv
    rw [M.conj_prod h₁.1,conj_neg,M.conj_prod h₁.1,he] at hh
    rw [M.P_action h₁]
    exact hh
  bracket := by
    intro v hv w hw t
    have hg := M.bracket_mem v w
    apply (M.fullK.component.fixing (M.point a)).path _ t
    exact fun r => ⟨M.fullK.path (M.K_path hg) r,
      flow_fixed (M.fixes (M.travel_mem a) hg.1 (odd_bracket hv hw)) r⟩
end Slice
end SymmetricPair
end
end PolarHeat
