/-
Coefficient constancy and absence of spurious sign classes for the half-spin period.
-/
import PolarHeat.PairReversal

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

variable {A : Packet V} {T U : V ≃ₗᵢ[ℝ] V} {p q : Finset (Fin (n+1))}

lemma Chart.spin_reduce (h : Chart r f) (ha : Paired f A) (p : Finset (Fin (n+1))) :
    A.c (signedSpin r f p) = A.c (signedSpin r f (if #p % 2 = 0 then ∅ else {0})) := by
  induction p using Finset.strongInductionOn with
  | _ p ih =>
    by_cases hc : 1 < #p
    · obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < #p)
      obtain ⟨j,hj,hij⟩ := exists_mem_ne hc i
      have hj' : j ∈ p.erase i := mem_erase.mpr ⟨hij,hj⟩
      let t := (p.erase i).erase j
      have ht : t ⊂ p := ssubset_trans (erase_ssubset hj') (erase_ssubset hi)
      have hu : #t % 2 = #p % 2 := by
        rw [show t = _ from rfl,card_erase_of_mem hj',card_erase_of_mem hi];omega
      have a : i ∉ t := fun h => notMem_erase _ _ (mem_of_mem_erase h)
      have b : j ∉ t := notMem_erase _ _
      have hf := h.change_two ha a b hij.symm
      have he : insert i (insert j t) = p := by
        rw [show t = _ from rfl,insert_erase hj',insert_erase hi]
      rw [he] at hf
      rw [hf,ih _ ht,hu]
    by_cases hp : #p = 0
    · rw [card_eq_zero.mp hp];simp
    obtain ⟨i,rfl⟩ := card_eq_one.mp (show #p = 1 by omega)
    simpa using h.change_one ha i 0

theorem Chart.spin_equal (h : Chart r f) (ha : Paired f A) (hp : selected p) (hq : selected q) :
    A.c (signedSpin r f p) = A.c (signedSpin r f q) := by
  rw [h.spin_reduce ha p,h.spin_reduce ha q,show #p % 2 = #q % 2 from
    Eq.trans hp (Eq.symm hq)]

end
end PolarHeat.ClassicalType
