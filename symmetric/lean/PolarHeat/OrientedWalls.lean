/-
Pointwise identification of the three sets of roots on the face.
-/
import PolarHeat.OrientedAlcove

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

namespace Chamber

variable {γ : ι → V}

namespace AtFace
variable (h : AtFace R γ q)
include h

theorem one : walls R q = univ.filter (fun i => ⟪γ i,q⟫ = 1) := by simp [walls,h.value]

theorem zero : thru R q = univ.filter (fun i => ⟪γ i,q⟫ = 0) := by
  ext i
  simp [thru,← h.value]

theorem nonzero :
    univ.filter (fun i => ⟪(R i).a,q⟫ ≠ 0) = univ.filter (fun i => ⟪γ i,q⟫ ≠ 0) := by
  ext i
  simp [← h.value]

theorem regular :
    ordinary R q = univ.filter (fun i => 0 < ⟪γ i,q⟫ ∧ ⟪γ i,q⟫ < 1) := by
  simp only [ordinary,h.value]

theorem near :
    ∀ᶠ x in 𝓝 q, ∀ i, ⟪γ i,q⟫ ≠ 0 → 0 < ⟪γ i,x⟫ := by
  rw [eventually_all]
  intro i
  by_cases he : ⟪γ i,q⟫ = 0
  · simp [he]
  have ht : 0 < ⟪γ i,q⟫ := lt_of_le_of_ne (h.bounds i).1 (Ne.symm he)
  exact ((show Continuous (fun x => ⟪γ i,x⟫) by fun_prop).continuousAt.eventually
    (lt_mem_nhds ht)).mono fun _ hh _ => hh

end AtFace

end Chamber
end
end PolarHeat.Stratum
