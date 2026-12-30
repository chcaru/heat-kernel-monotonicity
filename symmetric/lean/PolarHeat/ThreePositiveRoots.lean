/-
Nine positive root representatives for the cancellation case.
-/
import PolarHeat.TripleTaylor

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

def nine (r : ℝ) (f : Fin 3 → V) : Fin 9 → V :=
  let a := rescale r (f 0)
  let b := rescale r (f 1)
  let c := rescale r (f 2)
  ![a,b,c,a-b,a+b,a-c,a+c,b-c,b+c]

def nineM : Fin 9 → ℕ := ![2,2,2,1,1,1,1,1,1]

lemma nine_pos (i : Fin 9) : 0 < nineM i := by fin_cases i <;> decide

include h in
lemma Data.nine_sum (u : V → ℝ) (hu : Function.Even u) :
    mass R u = ∑ i, (nineM i : ℝ) * u (nine r f i) := by
  rw [h.three_mass _ hu]
  norm_num [Fin.sum_univ_succ,nine,nineM,pair]
  ring

end
end PolarHeat.ClassicalType
