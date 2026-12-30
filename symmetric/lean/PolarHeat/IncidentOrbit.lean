/-
One isometry for each distinct image of the point in the incident linear group.
-/
import PolarHeat.InwardMinimum
import PolarHeat.DistinctOrbit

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

abbrev images (R : ι → Factor V) (q : V) [Finite (stabilizer R q)] :=
  orbitSet (restricted R q) q

open Classical in
def witness (R : ι → Factor V) (q y : V) : stabilizer R q :=
  if h : ∃ g : stabilizer R q, g.val q = y then h.choose else 1

omit [FiniteDimensional ℝ V] [Fintype ι] in
lemma incident_finite [Finite (group R)] (q : V) : Finite (stabilizer R q) :=
  Finite.of_injective (Subgroup.inclusion (incident_le R q))
    (Subgroup.inclusion_injective (incident_le R q))

omit [FiniteDimensional ℝ V] [Fintype ι] in
lemma image_value [Finite (stabilizer R q)] (hy : y ∈ images R q) :
    (witness R q y).val q = y := by
  have he : ∃ g : stabilizer R q, g.val q = y := in_orbit.mp hy
  rw [witness,dif_pos he]
  exact he.choose_spec

omit [FiniteDimensional ℝ V] [Fintype ι] in
theorem image_inner (T : stabilizer R q) (x z : V) : ⟪z,T.val.symm x⟫ = ⟪T.val z,x⟫ := by
  simpa using (T.val.inner_map_map z (T.val.symm x)).symm

end
end PolarHeat.Stratum
