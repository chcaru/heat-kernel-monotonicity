/-
Summing the two incident unit-wall normals with the correct multiplicities and orientations.
-/
import PolarHeat.NineIncident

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

def totalNormal (R : ι → Factor V) (z : V) :=
  ∑ i ∈ walls R z, ((R i).m * ⟪(R i).a,z⟫) • (R i).a

include h in
theorem Data.two_normals (hs : Simple R) :
    totalNormal R (point f 1 2) = nine r f 4 + nine r f 6 := by
  classical
  obtain ⟨e,he⟩ := h.nine_equiv hs
  unfold totalNormal walls
  rw [sum_filter,← Equiv.sum_comp e]
  have ht (i : Fin 9) :
      (if |⟪(R (e i)).a,point f 1 2⟫| = 1 then
        ((R (e i)).m * ⟪(R (e i)).a,point f 1 2⟫) • (R (e i)).a else 0) =
      (if i = 4 ∨ i = 6 then nine r f i else 0) := by
    have hv := (h.nine_foot i).1
    have hi : |nineValue i| = 1 → nineValue i = 1 ∧ nineM i = 1 := by
      rw [(nine_cases i).2.1]
      rintro (rfl|rfl) <;> exact ⟨rfl,rfl⟩
    have hw : |⟪(R (e i)).a,point f 1 2⟫| = |nineValue i| := by
      rw [← hv]
      rcases (he i).1 with a|a <;> simp [a]
    simp only [hw,← (nine_cases i).2.1]
    split
    · rename_i ha
      rw [(he i).2,(hi ha).2,Nat.cast_one,one_mul]
      rw [(hi ha).1] at hv
      rcases (he i).1 with a|a
      · rw [a] at hv ⊢
        rw [hv,one_smul]
      rw [a,inner_neg_left,neg_eq_iff_eq_neg] at hv
      rw [a,hv,neg_smul,one_smul]
    rfl
  simp_rw [ht]
  rw [← sum_filter,show (univ.filter (fun i : Fin 9 => i = 4 ∨ i = 6)) = {4,6} by decide,
    sum_pair (by decide)]

end
end PolarHeat.ClassicalType
