/-
The copy with least scalar product supplies the full weight, and every other copy vanishes.
-/
import PolarHeat.IncidentOrbit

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

variable [Finite (stabilizer R q)]

theorem winner (h : StarFlow R G) (e : Line R q d) (hy : y ∈ images R q)
    (hm : ∀ z ∈ images R q, ⟪y,x⟫ ≤ ⟪z,x⟫) :
    W R q ((witness R q y).val.symm x) = whole R q x := by
  let T := witness R q y
  have hi : Inward R q (T.val.symm x) := by
    apply inward_minimum h
    intro A hA
    rw [image_inner,image_inner,show T.val q = y from image_value hy]
    exact hm _ (in_orbit.mpr ⟨T*⟨A,hA⟩,rfl⟩)
  exact (hi.weight e).trans (whole_invariant h T⁻¹.property x)

theorem other_zero (h : StarFlow R G) (e : Line R q d) (hy : y ∈ images R q) (hz : z ∈ images R q)
    (hne : z ≠ y) (hm : ⟪y,x⟫ ≤ ⟪z,x⟫) :
    W R q ((witness R q z).val.symm x) = 0 := by
  let T := witness R q z
  let A := T⁻¹ * witness R q y
  have ha : T.val (A.val q) = y := by
    change T.val (T.val.symm ((witness R q y).val q)) = y
    rw [LinearIsometryEquiv.apply_symm_apply,image_value hy]
  have ht : T.val q = z := image_value hz
  by_contra hn
  have hi := inward_strict h e hn A.property (fun he => hne (by rw [← ht,← ha,he]))
  change ⟪q,T.val.symm x⟫ < ⟪A.val q,T.val.symm x⟫ at hi
  rw [image_inner,image_inner,ht,ha] at hi
  exact hm.not_gt hi

end
end PolarHeat.Stratum
