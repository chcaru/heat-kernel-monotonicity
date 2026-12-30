/-
Half-sum formula and the supporting inequality for the linear part of the polar energy.
-/
import PolarHeat.DominantUnique
import PolarHeat.EnergySymmetry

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

/-- Choose the positive sign of a restricted root using the regular height q. -/
def marked (q a : V) := if 0 < ⟪a,q⟫ then a else -a

/-- Half sum of the positive restricted roots, including multiplicities. -/
def rho (R : ι → Factor V) (q : V) : V :=
  (1 / 2 : ℝ) • ∑ i, (R i).m • marked q (R i).a

lemma marked_pos (f : Oriented R q) (i : ι) : marked q (R i).a ∈ pos R q := by
  have h : (R i).a ∈ roots R := ⟨i,Or.inl rfl⟩
  unfold marked
  split
  · exact ⟨h,by assumption⟩
  next hn => exact (f.sign h).resolve_left (fun hh => hn hh.2)

lemma abs_marked (q a u : V) : |⟪marked q a,u⟫| = |⟪u,a⟫| := by
  unfold marked
  split <;> simp [real_inner_comm a u]

theorem rho_le (R : ι → Factor V) (q u : V) : ⟪rho R q,u⟫ ≤ linearCost R u / 2 := by
  rw [rho,real_inner_smul_left,sum_inner,one_div,inv_mul_eq_div]
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => ?_) two_pos.le
  dsimp only
  rw [real_inner_smul_left,← abs_marked q]
  exact mul_le_mul_of_nonneg_left (le_abs_self _) (R i).nonneg

lemma rho_eq (f : Oriented R q) (h : Dominant R q u) : ⟪rho R q,u⟫ = linearCost R u / 2 := by
  rw [rho,real_inner_smul_left,sum_inner,one_div,inv_mul_eq_div]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  dsimp only
  rw [real_inner_smul_left,← abs_marked q,abs_of_nonneg]
  rw [real_inner_comm]
  exact h _ (marked_pos f i)

theorem Dominant.energy_eq (h : Dominant R q u) (f : Oriented R q) :
    energy R u = ‖u‖^2 + ⟪rho R q,u⟫ := by rw [split_energy,rho_eq f h]

end
end PolarHeat.Harmonic
