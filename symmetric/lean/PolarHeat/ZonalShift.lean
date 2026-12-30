/-
The action of each antipodal map and descent of the tensor to the even quotient.
-/
import PolarHeat.ZonalTensor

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

open scoped ContDiff
namespace Spheres
variable {J : Fin (n+1) → ℕ}

theorem tensor_shift (h : Chart r f) (s : ℝ) (J : Fin (n+1) → ℕ) (x : V) (i) :
    tensor r s f J (x+f i) = (-1:ℝ)^(J i) * tensor r s f J x := by
  have he := rest_shift h s J x i 1
  have hd := shift h x i 1
  rw [one_smul] at he
  rw [one_smul,one_mul] at hd
  rw [factor _ _ _ _ _ i,hd,antipodal,he,factor _ _ _ _ x i,mul_assoc]

theorem aligned_periodic (h : Chart r f) (hs : 0 < s) :
    Periodic (even f) (tensor r s f J) ↔ Aligned J := by
  constructor
  · intro hp
    apply aligned_iff.mpr
    intro i j
    have he := hp (0 + (f i + f j)) _ (sum_mem f i j)
    rw [add_sub_cancel_right,← add_assoc,tensor_shift h,tensor_shift h,tensor_zero hs,
      mul_one,← pow_add] at he
    by_contra hn
    have ho := Nat.not_even_iff_odd.mp hn
    rw [Nat.add_comm,ho.neg_one_pow] at he
    norm_num at he
  intro hj x z hz
  suffices Function.Periodic (tensor r s f J) z from this.sub_eq x
  induction hz using Submodule.span_induction with
  | zero => intro x; simp
  | mem y hy =>
    obtain ⟨i,j,rfl⟩ := hy
    intro u
    rw [← add_assoc,tensor_shift h,tensor_shift h,← mul_assoc,← pow_add,
      (aligned_iff.mp hj j i).neg_one_pow,one_mul]
  | add _ _ _ _ a b => exact a.add_period b
  | smul c _ _ a => exact a.zsmul c

end Spheres
end
end PolarHeat.ClassicalType
