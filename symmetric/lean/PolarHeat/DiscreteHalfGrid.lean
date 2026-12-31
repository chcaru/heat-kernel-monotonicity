/-
Discreteness of all submodules of the half-integer parity grid.
-/
import PolarHeat.ParityRelativeIndex

open MeasureTheory Finset Module
open scoped RealInnerProductSpace

namespace PolarHeat.ClassicalType
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {n : ℕ} {f : Fin (n+1) → V} {r : ℝ} {x y : V}
    {L M : Submodule ℤ V}

open PDE

lemma half_double (h : x ∈ half f) : (2:ℤ) • x ∈ cube f := by
  by_cases he : x ∈ cube f
  · exact (cube f).smul_mem _ he
  have hp := half_cases h he
  have ht := (cube f).smul_mem (2:ℤ) hp
  rw [smul_sub,two_smul ℤ ((1/2:ℝ) • ∑ i, f i),← add_smul,show (1/2:ℝ)+1/2 = 1 by norm_num,one_smul] at ht
  simpa using (cube f).add_mem ht ((cube f).sum_mem (t:=univ) (f:=f) (fun i _ => unit_mem f i))

theorem Chart.discrete_grid (h : Chart r f) (hu : L ≤ half f) : DiscreteTopology L := by
  apply discreteTopology_of_isOpen_singleton_zero
  have ho : IsOpen {x : L | ∀ i, |entry r f ((2:ℤ) • x.val) i| < 1} := by
    rw [Set.setOf_forall]
    apply isOpen_iInter_of_finite
    intro i
    unfold entry
    exact isOpen_lt (by fun_prop) continuous_const
  convert ho using 1
  ext x
  change x = 0 ↔ ∀ i, |entry r f ((2:ℤ) • x.val) i| < 1
  constructor
  · rintro rfl
    simp [entry]
  intro hx
  have he : (2:ℤ) • x.val = 0 := by
    apply h.ext
    intro i
    obtain ⟨z,hz⟩ := h.cube_entry (half_double (hu x.property)) i
    have ha := hx i
    rw [hz,abs_lt] at ha
    have hb : -1 < z ∧ z < 1 := by exact_mod_cast ha
    rw [hz,show z = 0 by omega]
    simp [entry]
  rw [← Int.cast_smul_eq_zsmul ℝ,Int.cast_ofNat] at he
  exact Subtype.ext ((smul_eq_zero.mp he).resolve_left two_ne_zero)

end
end PolarHeat.ClassicalType
