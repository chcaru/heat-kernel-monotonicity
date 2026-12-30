/-
The line hypothesis is equivalent to lying on the prescribed bounded faces and differentiating tangentially.
-/
import PolarHeat.FaceFactorization
import PolarHeat.StratumLine

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open Riemann Geometry
open scoped ContDiff
variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}

omit [Fintype ι] in
theorem line_iff :
    Line R q d ↔ (∀ i, |⟪(R i).a,q⟫| ≤ 1) ∧
      (∀ i, ⟪(R i).a,q⟫ = 0 ∨ |⟪(R i).a,q⟫| = 1 → ⟪(R i).a,d⟫ = 0) := by
  refine ⟨fun h => ⟨h.bounds,h.incident⟩,fun ⟨h,h'⟩ => ⟨h,fun i hi => h' i ?_⟩⟩
  by_cases ha : ⟪(R i).a,q⟫ = 0
  · exact Or.inl ha
  right
  refine (h i).eq_or_lt.resolve_right fun hb => ?_
  have hp := sine_range (abs_pos.mpr ha) hb
  rcases le_total 0 ⟪(R i).a,q⟫ with he|he
  · rw [abs_of_nonneg he,hi] at hp
    exact hp.false
  rw [abs_of_nonpos he,mul_neg,sin_neg,hi,neg_zero] at hp
  exact hp.false

end
end PolarHeat.Stratum
