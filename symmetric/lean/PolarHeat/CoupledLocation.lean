/-
Simultaneous location, active derivatives and uniform finite-list assertions in Section 9.
-/
import PolarHeat.CutWallLocation
import PolarHeat.SubgroupInterior
import PolarHeat.CentralList

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Deck
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {ι : Type} {R : ι → Factor V}
    {L H Q : Submodule ℤ V} {i j k : ι} {x y z : V}

variable {ξ w : V}

def Location (R : ι → Factor V) (L H : Submodule ℤ V) (z : V) (i : ι) : Prop :=
  let ξ := part R z i
  let u := z-ξ
  let x := cutPoint z ξ
  let Q := corootSpan R
  Cutting L H z ξ ∧ ⟪ξ,u⟫ = 0 ∧ ‖ξ‖^2 = (‖(R i).a‖^2)⁻¹ ∧
    ratio z ξ ∈ Set.Ioo (0:ℝ) (1/2) ∧
    u = (1/2:ℝ) • (z + Harmonic.reflect (R i).a z) ∧
    (∀ j, |⟪(R j).a,u⟫| ≤ 1) ∧ |⟪(R i).a,x⟫| = 1 ∧
    (∀ j, j ≠ i → |⟪(R j).a,x⟫| < 1) ∧
    InCell L x ∧ InCell L (x-z) ∧ ‖x-z‖ = ‖x‖ ∧
    x-z ∈ interior {v | InCell Q v} ∧
    (∀ w ∈ H, 2 * ⟪z,w⟫ ≤ ‖w‖^2 ∧ 2 * ⟪ξ,w⟫ ≤ ‖w‖^2) ∧
    (∀ w, Nearest L x w → w ∉ H → w = z) ∧
    (∀ w ∈ H, cost Q w x = ‖x‖^2 / 2 →
      HasDerivAt (fun s : ℝ => cost Q w (x + s • u)) (ratio z ξ * ‖u‖^2) 0) ∧
    (∀ w ∈ L, (centralList Q w).Finite) ∧
    (∀ᶠ s : ℝ in 𝓝 0, InCell Q (x + s • u) ∧
      ∀ w ∈ L, IsLeast ((fun a => ‖x + s • u - a‖^2 / 2) '' centralList Q w)
        (cost Q w (x + s • u)))

end
end PolarHeat.Deck
