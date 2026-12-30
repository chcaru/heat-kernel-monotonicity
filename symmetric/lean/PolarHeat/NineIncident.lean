/-
The two unit walls and the one wall through the pole, allowing arbitrary sign choices.
-/
import PolarHeat.NineFoot
import PolarHeat.NineEnumeration
import PolarHeat.StratumLine

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Face

variable {f : Fin 3 → V} {r : ℝ} {x y z : V} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Triple
open scoped ContDiff

variable {i j : Fin 9} (h : Data (n := 2) r 2 0 1 f R L)

open Stratum

theorem nine_cases (i : Fin 9) :
    |nineValue i| ≤ 1 ∧ (|nineValue i| = 1 ↔ i = 4 ∨ i = 6) ∧
      (nineValue i = 0 ↔ i = 7) ∧ (nineValue i = 0 ∨ |nineValue i| = 1 → nineSlope i = 0) := by
  fin_cases i <;> norm_num [nineValue,nineSlope] <;> decide

include h in
theorem Data.nine_line (hs : Simple R) : Line R (point f 1 2) (direction f 1 2) := by
  obtain ⟨e,he⟩ := h.nine_equiv hs
  have hv (i : Fin 9) (x : V) : |⟪(R (e i)).a,x⟫| = |⟪nine r f i,x⟫| := by
    rcases (he i).1 with a|a <;> simp [a]
  have hb (i : ι) : |⟪(R i).a,point f 1 2⟫| ≤ 1 := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [hv,(h.nine_foot j).1]
    exact (nine_cases j).1
  refine ⟨hb,?_⟩
  intro i hi
  have hs : ⟪(R i).a,point f 1 2⟫ = 0 ∨ |⟪(R i).a,point f 1 2⟫| = 1 := by
    by_contra! hn
    exact active.sin ⟨abs_pos.mpr hn.1,(hb i).lt_of_ne hn.2⟩ hi
  obtain ⟨j,rfl⟩ := e.surjective i
  rw [← abs_eq_zero,hv,(h.nine_foot j).2,abs_eq_zero]
  rw [← abs_eq_zero,hv,(h.nine_foot j).1,abs_eq_zero] at hs
  exact (nine_cases j).2.2.2 hs

end
end PolarHeat.ClassicalType
