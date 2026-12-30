/-
The linear parts of the incident affine reflections form a subgroup of the ordinary Weyl group.
-/
import PolarHeat.IncidentRoots
import PolarHeat.FiniteWeyl
import PolarHeat.SymmetricAction
import PolarHeat.IncidentOperator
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

abbrev restricted (R : ι → Factor V) (q : V) (i : {i // inc q (R i).a}) := R i.1
abbrev stabilizer (R : ι → Factor V) (q : V) := group (restricted R q)

omit [FiniteDimensional ℝ V] [Fintype ι] in
lemma incident_le (R : ι → Factor V) (q : V) : stabilizer R q ≤ group R := by
  apply Subgroup.closure_mono
  rintro _ ⟨i,rfl⟩
  exact ⟨i.val,rfl⟩

omit [FiniteDimensional ℝ V] [Fintype ι] in
lemma incident_period (c : CentralForm R L) (hA : A ∈ stabilizer R q) : q - A q ∈ L := by
  refine group.generate (P := fun T => q - T q ∈ L) (by simp) ?_ hA
  intro i U _ hU
  let r := bounce (R i.val).a
  have hm : r (q-U q) ∈ L := reflect_period c i.val hU
  have hh := L.add_mem (bounce_period c i.property) hm
  rw [map_sub] at hh
  change q - r (U q) ∈ L
  convert! hh using 1
  change _ = q - r q + (r q - r (U q))
  abel

lemma incident_permutation (h : StarFlow R G) (hA : A ∈ stabilizer R q) : Permutes R A :=
  h.central.permutes (group.invariant h.weyl ⟨A,incident_le _ _ hA⟩)

end
end PolarHeat.Stratum
