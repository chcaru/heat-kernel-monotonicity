/-
A trace maximum gives commuting directions in any compact isotropy subgroup containing the required bracket flows.
-/
import PolarHeat.StabilizerGraphs
import PolarHeat.StabilizerMaximum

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

theorem align (v w : T)
    (hy : ∀ U ∈ G.carrier, ∀ t, flow ⁅M.P (M.action U w),M.P v⁆ t ∈ G.carrier) :
    ∃ U ∈ G.carrier, Commute (M.P (M.action U w)) (M.P v) := by
  let f := fun U => traceForm (M.P v) (M.P (M.action U w))
  have hf : Continuous f := (traceForm (M.P v)).continuous.comp
    (M.P.continuous.comp (M.continuous_action w))
  obtain ⟨U,hu,hmax⟩ := G.compact.exists_isMaxOn ⟨1,G.one⟩ hf.continuousOn
  refine ⟨U,hu,?_⟩
  let z := M.action U w
  let A := ⁅M.P z,M.P v⁆
  have ha : A ∈ M.k := M.bracket_mem z v
  let g := fun t => traceForm (M.P v) (M.P (M.action (flow A t) z))
  have he : IsLocalMax g 0 := by
    apply Eventually.of_forall
    intro t
    have hm : flow A t * U ∈ G.carrier := G.mul (hy U hu t) hu
    have hi : f (flow A t * U) ≤ f U := hmax hm
    simpa only [g,z,f,M.action_mul (M.K_path ha t) (G.subset hu),start,M.action_one] using hi
  have hd : HasDerivAt g (traceForm (M.P v) (M.P (M.ad A z))) 0 :=
    (traceForm (M.P v)).hasFDerivAt.comp_hasDerivAt _
      (M.P.hasFDerivAt.comp_hasDerivAt _ (M.d_action ha z))
  have ht := he.hasDerivAt_eq_zero hd
  rw [M.P_ad ha,trace_symm,trace_invariant] at ht
  have hz : A = 0 := by
    by_contra hn
    exact (M.trace_pos ha.1 hn).ne' ht
  exact sub_eq_zero.mp hz

end Isotropy
end SymmetricPair
end
end PolarHeat
