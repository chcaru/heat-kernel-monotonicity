/-
Every nonempty radial eigenpacket contains a frequency attaining the energy of the level.
-/
import PolarHeat.BandBound
import PolarHeat.EnergySymmetry
import PolarHeat.StringEnergy

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

namespace Packet
variable [FiniteDimensional ℝ V] {A : Packet V}

omit [FiniteDimensional ℝ V] in
lemma no_remainder (p : CentralForm R L) (w : Weyl R) (hu : energy R u ≤ energy R v) :
    action R u (pairAt v) = energy R v * pairAt v u := by
  have hh : remainder R u (pairAt v) = 0 := by
    unfold remainder
    refine sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
    refine sum_eq_zero fun j hj => ?_
    have he := (string_strict (v := u) p w i (mem_range.mp hj)).2.trans_le hu
    have h₁ : v ≠ step (R i).a u j := fun e => he.ne (congrArg (energy R) e.symm)
    have h₂ : v ≠ -step (R i).a u j := fun e =>
      he.ne (by rw [e,energy_even])
    simp [pairAt,h₁,h₂]
  rw [action,hh,add_zero]
  by_cases h : v = u ∨ v = -u
  · rcases h with rfl|rfl
    · rfl
    rw [energy_even R u]
  simp [pairAt,(not_or.mp h).1,(not_or.mp h).2]

theorem Eigen.maximum (h : Eigen L R e A) (p : CentralForm R L) (w : Weyl R)
    (hs : A.S.Nonempty) : ∃ v ∈ A.S, energy R v = e := by
  obtain ⟨v,hv,h₀⟩ := exists_max_image A.S (energy R) hs
  refine ⟨v,hv,?_⟩
  have hp : 0 < A.weight (pairAt v) := by rw [A.value];exact mul_pos two_pos (A.pos _ hv)
  apply mul_right_cancel₀ hp.ne'
  rw [← h.test p (pair_even v),← A.scale]
  exact A.weight_congr fun u hu => (no_remainder p w (h₀ u hu)).symm

end Packet
end
end PolarHeat.Harmonic
