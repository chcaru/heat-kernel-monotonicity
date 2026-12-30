/-
One independent complex eigenfunction per dominant weight, with finite multiplicities.
-/
import PolarHeat.EqualEnergyExtraction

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

/-- All dominant integral weights, including zero. -/
def Weights (R : ι → Factor V) (L : Submodule ℤ V) (q : V) : Set V :=
  {x | integerOn L x ∧ Dominant R q x}

/-- The indices of one eigenvalue, with multiplicities retained. -/
def Level (R : ι → Factor V) (L : Submodule ℤ V) (q : V) (t : ℝ) : Set V :=
  {x | x ∈ Weights R L q ∧ rate (energy R x) = t}

theorem rate_injective : Function.Injective rate :=
  fun _ _ he => mul_left_cancel₀ (by positivity : (2*π)^2 ≠ 0) he

theorem level_finite [FiniteDimensional ℝ V]
    (R : ι → Factor V) (L : Submodule ℤ V) [DiscreteTopology L] [IsZLattice ℝ L]
    (q : V) (t : ℝ) : (Level R L q t).Finite := by
  refine (finite_sublevel R L (t / (2*π)^2)).subset ?_
  intro v hv
  refine ⟨hv.1.1,(le_div_iff₀ (by positivity : 0 < (2*π)^2)).mpr ?_⟩
  rw [mul_comm]
  exact hv.2.le

variable [Fintype (group R)]

theorem level_independent (p : CentralForm R L) (f : Oriented R q)
    {A : Level R L q t → Functional V} (h : ∀ i, Polynomial R L q i.val (A i)) :
    LinearIndependent ℂ (fun i => monic R i.val (A i)) := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  have he := congrArg (extract i.val) hc
  simp only [map_sum,map_smul,map_zero] at he
  rw [sum_eq_single_of_mem i hi] at he
  · rwa [(h i).extract_monic p f i.property.1.2 le_rfl,if_pos rfl,smul_eq_mul,mul_one] at he
  intro j _ hji
  have hu := rate_injective (j.property.2.trans i.property.2.symm)
  rw [(h j).extract_monic p f i.property.1.2 hu.le,if_neg
    (fun e => hji (Subtype.ext e.symm)),smul_zero]

end
end PolarHeat.Harmonic
