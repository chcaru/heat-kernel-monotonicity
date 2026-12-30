/-
The two systems of short logarithms span complementary orthogonal subspaces.
-/
import PolarHeat.ProjectionDerivative

open Filter Topology Set
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {A B X : Type} [MetricSpace A] [MetricSpace B] [MetricSpace X]

namespace Rectangle
variable (p : Rectangle X A B) {x y z : X}

open SymmetricPair
variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} {q : M.Orbit X} (d : q.Normal)
    {v w : T} {t : ℝ}

variable [FiniteDimensional ℝ T]

open Submodule

theorem short_normal (hv : v ∈ (p.directions d)ᗮ) (hs : ‖v‖ < d.r) :
    v ∈ p.swap.horizontalLogs d := by
  obtain ⟨w,hw,he⟩ := p.projected d hs
  have hh : ⟪v,w⟫ = 0 := by rw [real_inner_comm];exact hv _ (subset_span hw)
  have hz := norm_eq_zero.mp (sq_eq_zero_iff.mp ((p.project_inner d hs hw he).symm.trans hh))
  rw [hz,q.zero] at he
  exact ⟨hs,he.symm⟩

theorem complement : (p.directions d)ᗮ = p.swap.directions d := by
  refine le_antisymm (fun v hv => ?_) (Submodule.span_le.mpr (fun v hv => ?_))
  · by_cases hz : v = 0
    · exact hz.symm ▸ Submodule.zero_mem _
    let t := d.r/2/‖v‖
    have ht : 0 < t := div_pos (half_pos d.pos) (norm_pos_iff.mpr hz)
    have hs : ‖t • v‖ < d.r := by
      rw [norm_smul,Real.norm_of_nonneg ht.le,show t * ‖v‖ = d.r/2 from
        div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
      exact half_lt_self d.pos
    have hh := p.short_normal d ((p.directions d)ᗮ.smul_mem t hv) hs
    simpa only [inv_smul_smul₀ ht.ne'] using
      (p.swap.directions d).smul_mem t⁻¹ (subset_span hh)
  intro w hw
  induction hw using Submodule.span_induction with
  | mem w hw => rw [real_inner_comm]; exact p.cross_zero d hv hw
  | zero => exact inner_zero_left _
  | add _ _ _ _ ha hb => rw [inner_add_left,ha,hb,add_zero]
  | smul _ _ _ ha => rw [real_inner_smul_left,ha,mul_zero]

end Rectangle
end
end PolarHeat
