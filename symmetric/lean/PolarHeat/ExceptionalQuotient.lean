/-
A cyclic representative, reduced modulo the common denominator, for every coweight.
-/
import PolarHeat.ExceptionalGenerator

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

theorem residue (ht : T.Checked) (e : T.Residues) (hx : x ∈ maximal T a) :
    ∃ k : ℤ, x - k • weights T a T.first ∈ lattice a := by
  induction hx using Submodule.span_induction with
  | mem v h =>
    obtain ⟨i,rfl⟩ := h
    exact ⟨_, difference ht e a i⟩
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ ih jh =>
    obtain ⟨i,hi⟩ := ih
    obtain ⟨j,hj⟩ := jh
    refine ⟨i+j,?_⟩
    rw [add_smul,add_sub_add_comm]
    exact (lattice a).add_mem hi hj
  | smul b x _ ih =>
    obtain ⟨i,hi⟩ := ih
    refine ⟨b*i,?_⟩
    rw [mul_smul,← smul_sub]
    exact Submodule.smul_mem _ _ hi

theorem reduced (ht : T.Checked) (e : T.Residues) (hx : x ∈ maximal T a) :
    ∃ k : ℤ, 0 ≤ k ∧ k < T.δ ∧ x - k • weights T a T.first ∈ lattice a := by
  obtain ⟨k,hk⟩ := residue ht e hx
  refine ⟨_,Int.emod_nonneg k ht.δpos.ne',Int.emod_lt_of_pos k ht.δpos,?_⟩
  rw [Int.emod_def,sub_smul,sub_sub_eq_add_sub, mul_comm T.δ,mul_smul,scale_weights ht,
    add_sub_right_comm]
  exact Submodule.add_mem _ hk (Submodule.smul_mem _ _ (combine_mem _ _))

end
end PolarHeat.Exceptional
