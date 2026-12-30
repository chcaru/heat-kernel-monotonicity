/-
The two-sided product J₀ is invariant under every incident reflection, including nonreduced root pairs.
-/
import PolarHeat.IncidentGroup
import PolarHeat.ConeWeight
import PolarHeat.StarFlow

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

open Harmonic
variable [FiniteDimensional ℝ V] {G : ℝ → V → ℝ}
    {A T : V ≃ₗᵢ[ℝ] V} {u w z : V} {s : ℝ}

def whole (R : ι → Factor V) (q z : V) :=
  ∏ i ∈ incident R q, |⟪(R i).a,z⟫| ^ mult (R i)

theorem whole_invariant (h : StarFlow R G) (hA : A ∈ stabilizer R q) (z : V) :
    whole R q (A z) = whole R q z := by
  obtain ⟨e,he⟩ := incident_permutation h hA
  have hp := incident_period h.central hA
  rw [whole,whole,incident,prod_filter,prod_filter,← Equiv.prod_comp e]
  refine prod_congr rfl fun i _ => ?_
  have hm : mult (R (e i)) = mult (R i) := by simp only [mult,(he i).1]
  rw [hm]
  have hi := move_inc h.central hp (he i)
  have hh : |⟪(R (e i)).a,A z⟫| = |⟪(R i).a,z⟫| := by
    rw [← A.inner_map_map (R i).a z]
    rcases (he i).2 with hu|hu <;> simp [hu]
  simp only [hi,hh]

omit [FiniteDimensional ℝ V] in
theorem whole_nonneg (R : ι → Factor V) (q z : V) : 0 ≤ whole R q z :=
  prod_nonneg fun _ _ => by positivity

end
end PolarHeat.Stratum
