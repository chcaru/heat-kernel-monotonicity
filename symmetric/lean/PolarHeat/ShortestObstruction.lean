/-
When the shortest-vector decomposition fails, an unbalanced acute triangle gives a late rise at its own center.
-/
import PolarHeat.ShortestOrthogonal
import PolarHeat.TriangleRise

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {t s r : ℝ} {x y q v w z : V}

variable {K : ℝ → Flat L → Flat L → ℝ} (k : Canonical K)

include k in
theorem Canonical.obstruction (m : Minimum L r)
    (h : ¬(Split L (Submodule.span ℤ (Roots L r))
      (L ⊓ (Submodule.span ℝ (Roots L r))ᗮ.restrictScalars ℤ) ∧
      ADE.SumAt r (Submodule.span ℤ (Roots L r)))) :
    ∃ q v w, Triple L q v w ∧ ¬(2*⟪v,w⟫ = ‖v‖^2 ∧ ‖w‖^2 = ‖v‖^2) ∧
      ∃ z,Nearest L q z ∧ ∀ᶠ t in atTop, 0 < FlatLaw.slope K q (q-z) t := by
  have hn : ¬TriangleLaw L := fun a =>
    h ⟨by rw [← orthPeriods_real];exact m.split a,m.sum_at a⟩
  unfold TriangleLaw at hn
  push Not at hn
  obtain ⟨q,v,w,c,hc⟩ := hn
  have hh : ¬(2*⟪v,w⟫ = ‖v‖^2 ∧ ‖w‖^2 = ‖v‖^2) := fun he => hc he.1 he.2
  exact ⟨q,v,w,c,hh,k.triple_rise c hh⟩
end
end PolarHeat
