/-
All fundamental coweights are congruent to integer multiples of the first.
-/
import PolarHeat.ExceptionalPeriods

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}

open Harmonic

theorem scale_weights (ht : T.Checked) (a : Fin n → V) (i) :
    T.δ • weights T a i = combine a (T.M i) := by
  have hp : (T.δ:ℝ) ≠ 0 := by exact_mod_cast ht.δpos.ne'
  rw [← Int.cast_smul_eq_zsmul ℝ,weights,smul_inv_smul₀ hp]

theorem difference (ht : T.Checked) (e : T.Residues) (a : Fin n → V) (i) :
    weights T a i - T.M i T.first • weights T a T.first ∈ lattice a := by
  have hp : (T.δ:ℝ) ≠ 0 := by exact_mod_cast ht.δpos.ne'
  choose k hk using (fun j => e.factor i j)
  convert combine_mem a k using 1
  simp only [weights,combine,← Int.cast_smul_eq_zsmul ℝ,Finset.smul_sum,← Finset.sum_sub_distrib,
    smul_smul]
  refine sum_congr rfl fun j _ => ?_
  have he := congrArg (Int.cast : ℤ → ℝ) (hk j)
  simp only [Int.cast_sub, Int.cast_mul] at he
  rw [← sub_smul]
  congr 1
  field_simp
  linarith

end
end PolarHeat.Exceptional
