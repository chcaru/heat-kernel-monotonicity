/-
Parity gives the matching lower bound in the simultaneous-antipode distance formula.
-/
import PolarHeat.LockedUpperCost
import PolarHeat.IndependentProjection

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open Submodule
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {L : Submodule ℤ V} {S : Submodule ℝ V} {x y : V}

namespace Deck

open PDE
variable {ι : Type} {R : ι → Factor V} {Q : Submodule ℤ V} {i j : ι}
    (p : Periods R L Q) (h : Lock R L i j)

include p h

theorem Lock.lower (hx : x ∈ block R i) (hy : y ∈ block R j)
    (hx' : ‖x‖ ≤ ‖axis R i‖) (hy' : ‖y‖ ≤ ‖axis R j‖)
    {z : V} (hz : z ∈ L) (hs : z ∈ block R i ⊔ block R j) :
    min (‖x‖^2+‖y‖^2) ((‖axis R i‖-‖x‖)^2+(‖axis R j‖-‖y‖)^2) ≤ ‖x+y-z‖^2 := by
  obtain ⟨m,hm⟩ := p.integral_part i hz
  obtain ⟨n,hn⟩ := p.integral_part j hz
  have he := h.parts p hs
  rw [hm,hn] at he
  rw [he] at hz ⊢
  have ha : m • axis R i ∈ block R i := zsmul_mem ((block R i).smul_mem _
    (linked.refl _ _).mem) _
  have hb : n • axis R j ∈ block R j := zsmul_mem ((block R j).smul_mem _
    (linked.refl _ _).mem) _
  rw [add_sub_add_comm,h.norm ((block R i).sub_mem hx ha) ((block R j).sub_mem hy hb)]
  obtain ⟨t,ht⟩ := h.parity p hz
  by_cases hn' : m ≠ 0 ∧ n ≠ 0
  · exact min_le_of_right_le (add_le_add
      (pow_le_pow_left₀ (sub_nonneg.mpr hx') (axis_difference hn'.1) _)
      (pow_le_pow_left₀ (sub_nonneg.mpr hy') (axis_difference hn'.2) _))
  have hm' : ∃ k : ℤ, m = 2*k := by
    by_cases hm0 : m = 0
    · exact ⟨0,by omega⟩
    exact ⟨-t,by omega⟩
  have hn'' : ∃ k : ℤ, n = 2*k := by
    obtain ⟨k,hk⟩ := hm'
    exact ⟨k+t,by omega⟩
  exact min_le_of_left_le (add_le_add
    (pow_le_pow_left₀ (norm_nonneg _) (axis_even hm' hx') _)
    (pow_le_pow_left₀ (norm_nonneg _) (axis_even hn'' hy') _))

theorem Lock.cost [FiniteDimensional ℝ V] (d : IndependentPeriods L (block R i ⊔ block R j))
    (hx : x ∈ block R i) (hy : y ∈ block R j)
    (hx' : ‖x‖ ≤ ‖axis R i‖) (hy' : ‖y‖ ≤ ‖axis R j‖) {z : V} (hz : Nearest L (x+y) z) :
    ‖x+y-z‖^2 = min (‖x‖^2+‖y‖^2)
      ((‖axis R i‖-‖x‖)^2+(‖axis R j‖-‖y‖)^2) :=
  le_antisymm (h.upper p hx hy hx' hy' hz) (h.lower p hx hy hx' hy' hz.1
    (d.nearest (Submodule.add_mem _ (Submodule.mem_sup_left hx) (Submodule.mem_sup_right hy)) hz))

end Deck
end
end PolarHeat
