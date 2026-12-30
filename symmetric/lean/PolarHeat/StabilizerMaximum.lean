/-
The stationary condition for a compact stabilizer gives commuting transvections.
-/
import PolarHeat.IsotropyBracket
import PolarHeat.SkewTrace
import Mathlib.Analysis.Calculus.LocalExtr.Basic

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

/-- Maximize a trace coefficient over the isometries fixing both the pole
and y. The bracket need only vanish at y, where it is the infinitesimal
condition for moving through this same compact set. -/
theorem align (v w : T) (y : H)
    (hy : ∀ U ∈ M.K, U y = y → ⁅M.P (M.action U w),M.P v⁆ y = 0) :
    ∃ U ∈ M.K, U y = y ∧ Commute (M.P (M.action U w)) (M.P v) := by
  let C := M.K ∩ {U | U y = y}
  have hc : IsCompact C := M.K_compact.inter_right (isClosed_eq (by fun_prop) continuous_const)
  let f := fun U => traceForm (M.P v) (M.P (M.action U w))
  have hf : Continuous f := (traceForm (M.P v)).continuous.comp
    (M.P.continuous.comp (M.continuous_action w))
  obtain ⟨U,⟨hu,hu'⟩,hmax⟩ := hc.exists_isMaxOn ⟨1,M.K_one,rfl⟩ hf.continuousOn
  refine ⟨U,hu,hu',?_⟩
  let z := M.action U w
  let A := ⁅M.P z,M.P v⁆
  have ha : A ∈ M.k := M.bracket_mem z v
  have hh : A y = 0 := hy U hu hu'
  let g := fun t => traceForm (M.P v) (M.P (M.action (flow A t) z))
  have he : IsLocalMax g 0 := by
    apply Eventually.of_forall
    intro t
    have hm : flow A t * U ∈ C :=
      ⟨M.K_mul (M.K_path ha t) hu,by
        change (flow A t * U) y = y
        rw [mul_apply_eq_comp,show U y = y from hu',flow_fixed hh]⟩
    have hi : f (flow A t * U) ≤ f U := hmax hm
    simpa only [g,z,f,M.action_mul (M.K_path ha t) hu,start,M.action_one] using hi
  have hd : HasDerivAt g (traceForm (M.P v) (M.P (M.ad A z))) 0 :=
    (traceForm (M.P v)).hasFDerivAt.comp_hasDerivAt _
      (M.P.hasFDerivAt.comp_hasDerivAt _ (M.d_action ha z))
  have ht := he.hasDerivAt_eq_zero hd
  rw [M.P_ad ha,trace_symm,trace_invariant] at ht
  have hz : A = 0 := by
    by_contra hn
    exact (M.trace_pos ha.1 hn).ne' ht
  exact sub_eq_zero.mp hz

end SymmetricPair
end
end PolarHeat
