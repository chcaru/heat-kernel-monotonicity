/-
The rational-part test on any singular face, omitting the incident roots.
-/
import PolarHeat.RationalPart
import PolarHeat.NormalSlopeLimit

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat.Stratum
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y q d : V} {t : ℝ}

open ClassicalType Riemann Face
open scoped ContDiff

variable {G : ℝ → V → ℝ} {p b : ℝ → ℝ} {f g : ℝ → ℝ → ℝ}
variable {c : ℝ}

def varying (R : ι → Factor V) (q : V) :=
  univ.filter fun i => ⟪(R i).a,q⟫ ≠ 0 ∧ |⟪(R i).a,q⟫| ≠ 1

lemma Line.log_value (e : Line R q d) :
    ampSlope R q d =
      ∑ i ∈ varying R q, ((R i).m / 2 * ⟪(R i).a,d⟫) * fSlope ⟪(R i).a,q⟫ := by
  rw [ampSlope,varying,sum_filter]
  apply sum_congr rfl
  intro i _
  split
  · ring
  next hh =>
    have he : ⟪(R i).a,q⟫ = 0 ∨ |⟪(R i).a,q⟫| = 1 := by tauto
    rw [e.incident i he,mul_zero]

theorem Line.rational_test (e : Line R q d) (u v : ι → ℚ)
    (hu : ∀ i ∈ varying R q, (u i:ℝ) = ⟪(R i).a,q⟫)
    (hv : ∀ i ∈ varying R q, (v i:ℝ) = (R i).m / 2 * ⟪(R i).a,d⟫)
    (hh : ∑ i ∈ varying R q, v i / u i ≠ 0) :
    ampSlope R q d ≠ 0 := by
  rw [e.log_value]
  convert! RationalTest.rational_part _ u v hh using 1
  exact sum_congr rfl fun i hi => by rw [hu i hi,hv i hi]

end
end PolarHeat.Stratum
