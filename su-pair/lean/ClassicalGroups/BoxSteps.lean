/-
Weighted addition and removal of one box.
-/
import ClassicalGroups.PartitionLevel

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.LateTime
noncomputable section

open Weyl Transitions Moves

variable {n : ℕ} {T t : ℝ} {m : Fin n → ℤ}


def down (m : Fin n → ℤ) (i : Fin n) := -step (-m) i

theorem inverse_up (m : Fin n → ℤ) (i : Fin n) : down (step m i) i = m := by
  ext j;simp [down,step]

theorem inverse_down (m : Fin n → ℤ) (i : Fin n) : step (down m i) i = m := by
  ext j;simp [down,step]

def boost (i : Fin n) : Equiv.Perm (Fin n → ℤ) :=
  ⟨fun m => step m i,fun m => down m i,fun m => inverse_up m i,fun m => inverse_down m i⟩

def upPay (m : Fin n → ℤ) (i : Fin n) :=
  size m * size (step m i) * (Moves.scalar m i + 1)

def downPay (m : Fin n → ℤ) (i : Fin n) :=
  size m * size (down m i) * Moves.scalar m i

theorem equal_pay (m : Fin n → ℤ) (i : Fin n) :
    downPay (step m i) i = upPay m i := by
  rw [downPay,inverse_up,upPay,mul_comm (size m)]
  simp [Moves.scalar,step]

variable {d : ℕ}

theorem mass_up (h : InLevel d m) :
    ∑ i, upPay m i = ((n:ℝ)^2+d)*size m^2 := by
  obtain ⟨h0,h1,_⟩ := three_moments univ (scalar_inj h.1.injective)
  simp only [card_univ,Fintype.card_fin] at h0 h1
  have he : ∑ j, Moves.scalar m j = (n:ℝ)*(n-1)/2+d := by
    simp only [Moves.scalar,← Int.cast_sum,h.2.2,Int.cast_add,Int.cast_natCast,degree_real]
  rw [he] at h1
  have hf (i : Fin n) : upPay m i =
      size m^2 * (A (Moves.scalar m) univ i * Moves.scalar m i + A (Moves.scalar m) univ i) := by
    rw [upPay,step_ratio h.1.injective];ring
  simp only [hf,← mul_sum,sum_add_distrib,h1,h0]
  ring

theorem mass_down (h : InLevel d m) :
    ∑ i, downPay m i = d*size m^2 := by
  have hm : Function.Injective (-m) := fun _ _ he => h.1.injective (neg_injective he)
  obtain ⟨_,h1,_⟩ := three_moments univ (scalar_inj hm)
  have he : ∑ j, Moves.scalar (-m) j = -((n:ℝ)*(n-1)/2+d) := by
    simp only [Moves.scalar,← Int.cast_sum,Pi.neg_apply,sum_neg_distrib,h.2.2,Int.cast_neg,
      Int.cast_add,Int.cast_natCast,degree_real]
  rw [card_univ,Fintype.card_fin,he] at h1
  have hf (i : Fin n) : downPay m i =
      -(size m^2) * (A (Moves.scalar (-m)) univ i * Moves.scalar (-m) i) := by
    have hr := reflect_product m (down m i)
    rw [down,neg_neg,step_ratio hm] at hr
    have hs := reflect_product m m
    rw [downPay,down,← hr,← mul_assoc,hs]
    simp only [Moves.scalar,Pi.neg_apply,Int.cast_neg];ring
  simp only [hf,← mul_sum,h1]
  ring
end
end HeatKernel.FirstFoot.LateTime
