/-
Translations integral on the root lattice preserve the Jacobian and act by characters on orbit sums.
-/
import PolarHeat.WeightCharacter
import PolarHeat.RootDiscrete
import PolarHeat.SpectralFamily
import PolarHeat.PolarDensity

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

open Dynkin
variable {U T : V ≃ₗᵢ[ℝ] V} {m n : ℕ}

variable [Fintype (group R)] {g h : V → ℝ}

omit [Fintype (group R)] in
lemma congruent_character (hz : integerOn (rootLattice R) z) (h : u-v ∈ rootLattice R) :
    exponential u z = exponential v z := by
  have he := exponential_eq_one.mpr (hz _ h)
  rw [exponential_sub] at he
  exact mul_right_cancel₀ (right_ne_zero_of_mul (by rw [he];exact one_ne_zero))
    (he.trans (exponential_diag v z).symm)

variable [Fintype ι]

lemma orbit_character (p : CentralForm R L) (f : Oriented R q)
    (hu : u ∈ Weights R L q) (hz : integerOn (rootLattice R) z) (x : V) :
    orbitSum R u (x+z) = orbitSum R u x * exponential u z := by
  rw [orbitSum,Finset.sum_apply,Finset.sum_apply,sum_mul]
  refine sum_congr rfl fun v hv => ?_
  obtain ⟨k,rfl⟩ := in_orbit.mp hv
  rw [exponential_add,congruent_character hz (cone_root (hu.2.lower p f hu.1 k))]

omit [Fintype (group R)] in
lemma coweight_preserves (hz : integerOn (rootLattice R) z)
    (d : ι → ℕ) (x : V) : jac R d (x+z) = jac R d x := by
  unfold jac
  apply prod_congr rfl
  intro i _
  obtain ⟨m,hm⟩ := hz (R i).a (Submodule.subset_span ⟨i,Or.inl rfl⟩)
  rw [Factor.phase,Factor.phase,inner_add_right,real_inner_comm z (R i).a,hm,
    mul_add,mul_comm π (m:ℝ),sin_add_int_mul_pi,abs_mul,abs_zpow]
  simp

end
end PolarHeat.Harmonic
