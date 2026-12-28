/-
Identities at the centered lattice and the two half-shifts.
-/
import ClassicalGroups.QuadraticBalance

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


def Symmetric (s : ℝ) : Prop := s = 0 ∨ s = 1/2 ∨ s = -(1/2)

theorem Symmetric.even (hs : Symmetric s) (ht : 0 < t) (n : ℕ) (x : ℝ) :
    L n t ((-x)+s) = L n t (x+s) := by
  cases n with
  | zero => rw [L_empty ht]
  | succ n =>
    obtain ⟨F⟩ := factors (Nat.succ_pos n) ht
    apply F.even
    rcases hs with rfl|rfl|rfl
    · simp [P_even]
    · rw [P_add,P_add,P_even]
    simp only [← sub_eq_add_neg,P_sub,P_even]

theorem Symmetric.first (hs : Symmetric s) (ht : 0 < t) (n : ℕ) :
    deriv (L n t) s = 0 := by
  have he := odd_zero (f := fun x => L n t (x+s)) 1 (by decide) (hs.even ht n)
  simpa [J,iteratedDeriv_comp_add_const] using he

theorem mean_eq (n : ℕ) (ht : 0 < t) (s : ℝ) :
    mean n t s = raw n t (tilt n t s) 1 + n*y n s := (law_mean n ht s).tsum_eq

theorem Symmetric.mean_zero (hs : Symmetric s) (ht : 0 < t) (n : ℕ) :
    mean n t s = 0 := by
  have he := hs.first ht n
  have hg := (joint_tilts n ht).deriv 0 (tilt n t s)
  rw [← hankel_eq n ht] at hg
  rw [L_first ht] at he
  dsimp only at he
  rw [(hg.log (hankel_pos n ht _).ne').deriv] at he
  rw [mean_eq n ht,raw,M]
  apply mul_left_cancel₀ ht.ne'
  linarith only [he]

theorem Symmetric.squares (hs : Symmetric s) (ht : 0 < t) (n : ℕ) :
    HasSum (fun m : Config n => law t s m * S s m^2) (R n t s) := by
  simpa only [hs.mean_zero ht,sub_zero] using centered n ht s

theorem Symmetric.raw_one (hs : Symmetric s) (ht : 0 < t) (n : ℕ) :
    raw n t (tilt n t s) 1 = -(n*y n s) := by
  linarith [mean_eq n ht s,hs.mean_zero ht n]

theorem Symmetric.raw_two (hs : Symmetric s) (ht : 0 < t) (n : ℕ) :
    raw n t (tilt n t s) 2 = R n t s + (n*y n s)^2 := by
  have h1 : HasSum (fun m : Config n => law t s m * S s m) 0 := by
    rw [← hs.mean_zero ht n];exact (law_mean n ht s).summable.hasSum
  have hh := (((hs.squares ht n).sub (h1.mul_left (2*n*y n s))).add
    ((law_sum n ht s).mul_left ((n*y n s)^2)))
  refine (moment_sum n ht s 2).unique ?_
  simpa only [mul_zero,sub_zero,mul_one] using
    (hh.congr_fun (g := fun m => law t s m * total m^2) (fun m => by rw [S_eq];ring))
end
end HeatKernel.FirstFoot.Ensemble
