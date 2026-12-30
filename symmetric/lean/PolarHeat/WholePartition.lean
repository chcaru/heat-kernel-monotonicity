/-
A pointwise disjoint-weight decomposition over distinct incident images, valid also on every wall.
-/
import PolarHeat.IncidentWinner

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

theorem sectors [Finite (stabilizer R q)] (h : StarFlow R G) (e : Line R q d) (x : V) :
    ∑ y ∈ images R q, W R q ((witness R q y).val.symm x) = whole R q x := by
  classical
  have hn : (images R q).Nonempty := ⟨q,in_orbit.mpr (orbit_self _ _)⟩
  obtain ⟨y,hy,hm⟩ := exists_min_image (images R q) (fun z => ⟪z,x⟫) hn
  rw [sum_eq_single_of_mem y hy fun z hz he => other_zero h e hy hz he (hm z hz)]
  exact winner h e hy hm

theorem whole_cont [Finite (stabilizer R q)] (h : StarFlow R G) (e : Line R q d) :
    Continuous (whole R q) := by
  rw [← funext (sectors h e)]
  exact continuous_finsetSum _ fun _ _ => (weight_lip R q _).continuous.comp
    (LinearIsometryEquiv.continuous _)

end
end PolarHeat.Stratum
