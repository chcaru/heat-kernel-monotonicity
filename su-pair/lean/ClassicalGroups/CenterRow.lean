/-
Canonical symmetric zero labels for the centered one-cluster determinant and their integer probability law.
-/
import ClassicalGroups.FirstEnergy
import FirstFoot.ReverseZeros
import FirstFoot.DualAll
import FirstFoot.RayWindow

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Winding
noncomputable section

open Wronskians Gaussian ThetaRows Lattice RayCount Laurent Contour Sampling Transitions

variable {n : ℕ} {T t : ℝ} {X U : ℤ → ℝ}

structure Row (n : ℕ) (T : ℝ) where
  X : ℤ → ℝ
  hn : 0 < n
  ht : 0 < T
  lower : Lower n T X

theorem exists_row (hn : 0 < n) (ht : 0 < T) : Nonempty (Row n T) := by
  obtain ⟨X,hX,_⟩ := DualHeat.lower_exists_unique hn ht
  exact ⟨⟨X,hn,ht,hX⟩⟩

namespace Row

variable (R : Row n T)

def labels := relabel R.X 1

theorem ordered : OrderedLift n T R.labels := relabel_row R.lower.1 _

theorem tails : Tails R.labels := R.ordered.summable_odds R.ht

def law : IntegerLaw := R.tails.law 0

theorem mass_zero : 0 < R.law.mass 0 := (R.tails.active 0).mass_zero

theorem pf : PF R.law := (R.tails.active 0).conv.pf (trunc_pf _ _)

theorem reverse (i : ℤ) : R.X (-1-i) = -R.X i := by
  have h := R.lower.reverse_all R.hn R.ht i
  rw [show (n:ℤ)-1-i = -1-i+n by ring,R.lower.1.shift] at h
  linarith

theorem zero_pos : 0 < R.X 0 := by
  have h := R.lower.1.strict (show -1-0 < (0:ℤ) by decide)
  rw [R.reverse] at h
  linarith

theorem positive (i : ℕ) : 0 < R.X i := R.zero_pos.trans_le
  (R.lower.1.strict.monotone (by positivity))

theorem mirror (i : ℕ) : leftArg R.labels 0 i = -R.X i := by
  simp only [leftArg,labels,relabel,sub_zero,show -(i:ℤ)-1 = -1-i by ring,R.reverse]

theorem right (i : ℕ) : rightArg R.labels 0 i = -R.X i := by
  simp [rightArg,labels,relabel]

def α (i : ℕ) := exp (-(R.X i))

theorem alpha_range (i : ℕ) : R.α i ∈ Set.Ioo (0:ℝ) 1 :=
  ⟨exp_pos _,exp_lt_one_iff.mpr (neg_neg_of_pos (R.positive _))⟩

theorem alpha_sum : Summable R.α := by
  have hi : Function.Injective (fun i : ℕ => (i:ℤ)+1) :=
    fun _ _ he => Int.ofNat_injective (add_right_cancel he)
  refine ((R.tails 0).comp_injective hi).congr fun i => ?_
  have hp : ¬(i:ℤ)+1 ≤ 0 := by omega
  simp [odds,hp,labels,relabel,α]

theorem pair_id (i : ℕ) :
    RayCount.pair R.labels 0 i = (IntegerLaw.bern (R.alpha_range i).1).plus
      (IntegerLaw.bern (R.alpha_range i).1).flip := by
  unfold RayCount.pair
  simp only [R.right,R.mirror]
  rfl

theorem root_data : Roots n 0 (n+1) (1/2) R.ht R.X :=
  (lower_iff (DualHeat.all_turns R.hn (DualHeat.rotor_ne (by norm_num) (by norm_num)) 0)
    R.hn).mp R.lower
end Row
end
end HeatKernel.FirstFoot.Winding
