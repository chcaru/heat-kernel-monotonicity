/-
The restricted Jacobi frame resolves exactly and keeps every surviving multiplicity.
-/
import PolarHeat.SideProjections
import PolarHeat.JacobiNorm

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {x y : F} {i : M.Root F}

open Deck
variable [Fintype (M.Root F)] (p : M.Partition h S)
include p

omit [Fintype (M.Root F)] in
theorem outside_zero (x : M.side S) (j : M.Root F)
    (hn : j ∉ Set.range (fun a : Members (M.roots h) S => a.val)) :
    (M.joint j.val).starProjection (x:T) = 0 := by
  rcases p j with hj|hj
  · exact (hn ⟨⟨j,S.smul_mem _ hj⟩,rfl⟩).elim
  exact (M.joint j.val).starProjection_apply_eq_zero_iff.mpr (M.side_perp h x.property hj)

def localFrame (p : M.Partition h S) : JacobiFrame (rootsIn (M.roots h) S) where
  E := M.side S
  axis := M.localAxis h S
  root a := (M.joint a.val.val).comap (M.side S).subtype
  rank a := congrArg Nat.cast (Submodule.comapSubtypeEquivOfLe
    (M.side_root h (M.member_weight h a))).finrank_eq
  resolve x := by
    rw [M.local_flat]
    have ht := M.parseval h (x:T)
    refine ht.trans (congrArg (_ + ·) ?_)
    symm
    apply Fintype.sum_of_injective (fun a : Members (M.roots h) S => a.1)
      Subtype.val_injective
    · intro j hj
      rw [M.outside_zero h p x j hj,norm_zero,zero_pow (by decide : 2 ≠ 0)]
    intro a
    rw [M.local_root h x a]

theorem local_form (u : S) (x : M.side S) :
    (M.localFrame h p).form u x = ‖M.jacobi h u.val (x:T)‖^2 := by
  rw [JacobiFrame.form,M.parseval h (M.jacobi h u.val (x:T)),M.flat_component]
  apply congrArg₂ (· + ·)
  · exact congrArg (· ^ 2) (M.local_flat h x)
  apply Fintype.sum_of_injective (fun a : Members (M.roots h) S => a.1) Subtype.val_injective
  · intro j hj
    rw [M.root_component,M.outside_zero h p x j hj,smul_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]
  intro a
  rw [M.root_component,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,← M.pairing]
  exact congrArg (fun r : ℝ => _ * r^2) (M.local_root h x a)

end SymmetricPair
end
end PolarHeat
