/-
A consecutive chain gives every difference root, with its correct multiplicity.
-/
import PolarHeat.DifferenceCounting

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

variable {m : ℕ} {p : Fin m → V} {ρ t : ℝ} {i j k l : Fin m}

structure Steps (R : ι → Factor V) (ρ t M : ℝ) (p : Fin m → V) : Prop extends Equiaxial ρ t p where
  consecutive : ∀ (k : ℕ) (h : k+1 < m), mult R (p ⟨k+1,h⟩ - p ⟨k,by omega⟩) = M

namespace Steps
variable {M : ℝ} (d : Steps R ρ t M p) (h : System R) (hm : 0 < M)
include d h hm

theorem ordered (i : Fin m) (j : ℕ) (hj : j < m) (hi : i.val < j) :
    mult R (p ⟨j,hj⟩ - p i) = M := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases e : i.val = j
    · have hi' : i = ⟨j,by omega⟩ := Fin.ext e
      rw [hi']
      exact d.consecutive _ hj
    let a : Fin m := ⟨j+1,hj⟩
    let b : Fin m := ⟨j,by omega⟩
    have hab : a ≠ b := fun he => Nat.succ_ne_self j (congrArg Fin.val he)
    have hai : i ≠ a := fun he => hi.ne (congrArg Fin.val he)
    have hbi : i ≠ b := fun he => e (congrArg Fin.val he)
    have hp : p a-p b ∈ roots R := h.active.mp (by
      change 0 < mult R (p ⟨j+1,hj⟩ - p ⟨j,_⟩)
      rwa [d.consecutive])
    have ht := h.invariant hp (p b - p i)
    rw [map_sub,d.swap hab,d.swap hab,Equiv.swap_apply_right,
      Equiv.swap_apply_of_ne_of_ne hai hbi] at ht
    exact ht.trans (ih (by omega) (by omega))

theorem all (hne : i ≠ j) : mult R (p i-p j) = M := by
  rcases lt_or_gt_of_ne hne with he|he
  · rw [← mult_neg,neg_sub]
    exact d.ordered h hm i j.val j.isLt he
  exact d.ordered h hm j i.val i.isLt he

theorem difference (hne : i ≠ j) : p i-p j ∈ roots R :=
  h.active.mp ((d.all h hm hne).symm ▸ hm)

end Steps

end
end PolarHeat.Dynkin
