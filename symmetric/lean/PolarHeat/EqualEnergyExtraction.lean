/-
Even on a multiple spectral level, each dominant frequency singles out its own polynomial.
-/
import PolarHeat.MonicOrbitPolynomials
import PolarHeat.OrbitExtraction

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

variable [Fintype (group R)] {g h : V → ℝ}

variable {A B : Functional V}

open Classical in
theorem Polynomial.extract_monic (h : Polynomial R L q v A) (p : CentralForm R L)
    (f : Oriented R q) (hu : Dominant R q u) (he : energy R v ≤ energy R u) :
    extract u (monic R v A) = if u = v then 1 else 0 := by
  obtain ⟨s,hs,c,hc⟩ := h.expansion p f
  have hd : u ∈ orbit R v ↔ u = v := by
    refine ⟨?_,fun e => e ▸ orbit_self R v⟩
    rintro ⟨g,rfl⟩
    exact h.chamber.unique p f h.dual _ hu
  rw [hc,map_add,map_sum,extract_orbit,if_congr hd rfl rfl]
  refine add_eq_left.mpr (sum_eq_zero fun i _ => ?_)
  have hi : u ∉ orbit R i.val := by
    intro h'
    have hk := (hs i.property).2.2.2
    exact he.not_gt ((orbit_energy f.inv h').trans_lt hk)
  rw [(extract u).map_smul_of_tower,extract_orbit,if_neg hi,smul_zero]

end
end PolarHeat.Harmonic
