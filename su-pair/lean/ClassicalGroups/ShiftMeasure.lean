/-
The normalized law on all ordered tuples agrees with the tilt. Translation adds a constant to the total.
-/
import ClassicalGroups.TodaLog

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


def S (s : ℝ) (m : Config n) := ∑ i, (coord (m i) + y n s)
def Q (s : ℝ) (m : Config n) := ∑ i, (coord (m i) + y n s)^2
def mass (t s : ℝ) (m : Config n) := volume m * exp (-t*Q s m)
def law (t s : ℝ) (m : Config n) := mass t s m / H n t s
def mean (n : ℕ) (t s : ℝ) := ∑' m : Config n, law t s m * S s m
def variance (n : ℕ) (t s : ℝ) := ∑' m : Config n, law t s m * (S s m - mean n t s)^2

theorem split (t s : ℝ) (m : Config n) :
    mass t s m = exp (-t*n*y n s^2) * (weight t m * exp (tilt n t s * total m)) := by
  have he : Q s m = (∑ i, coord (m i)^2) + 2*y n s*total m + n*y n s^2 := by
    simp only [Q,total,add_sq,show ∀ i, 2*coord (m i)*y n s = 2*y n s*coord (m i) from
      fun i => by ring,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [mass,he,weight,tilt,mul_left_comm (exp _),mul_assoc (volume m),← exp_add,← exp_add]
  congr 2
  ring

theorem mass_sum (n : ℕ) (ht : 0 < t) (s : ℝ) : HasSum (mass (n:=n) t s) (H n t s) :=
  ((determinant n ht _).mul_left _).congr_fun (split t s)

theorem law_pos (ht : 0 < t) (s : ℝ) (m : Config n) : 0 ≤ law t s m :=
  div_nonneg (by unfold mass volume; positivity) (H_pos n ht s).le

theorem law_eq (t s : ℝ) (m : Config n) :
    law t s m = weight t m * exp (tilt n t s * total m) / hankel n t (tilt n t s) := by
  rw [law,H,split,mul_div_mul_left _ _ (exp_pos _).ne']

theorem law_sum (n : ℕ) (ht : 0 < t) (s : ℝ) : HasSum (law (n:=n) t s) 1 := by
  have h := (mass_sum n ht s).div_const (H n t s)
  rw [div_self (H_pos n ht s).ne'] at h
  exact h

theorem moment_sum (n : ℕ) (ht : 0 < t) (s : ℝ) (k : ℕ) : HasSum
    (fun m : Config n => law t s m * total m ^ k)
    (moment (weight (n:=n) t) total k (tilt n t s) / hankel n t (tilt n t s)) := by
  refine (((joint_tilts n ht).sum k (tilt n t s)).hasSum.div_const _).congr_fun fun m => ?_
  rw [law_eq t,term]
  ring


theorem S_eq (s : ℝ) (m : Config n) : S s m = total m + n*y n s := by
  simp [S,total,sum_add_distrib]

theorem law_mean (n : ℕ) (ht : 0 < t) (s : ℝ) :
    HasSum (fun m : Config n => law t s m * S s m)
      (moment (weight (n:=n) t) total 1 (tilt n t s) / hankel n t (tilt n t s) + n*y n s) := by
  simpa only [S_eq,mul_add,pow_one,one_mul] using
    (moment_sum n ht s 1).add ((law_sum n ht s).mul_right (n*y n s))

theorem centered (n : ℕ) (ht : 0 < t) (s : ℝ) :
    HasSum (fun m : Config n => law t s m * (S s m - mean n t s)^2) (R n t s) := by
  let a := moment (weight (n:=n) t) total 1 (tilt n t s) / hankel n t (tilt n t s)
  have h1 : deriv (hankel n t) = moment (weight (n:=n) t) total 1 := by
    rw [hankel_eq n ht]
    exact funext fun z => ((joint_tilts n ht).deriv 0 z).deriv
  have h2 : deriv (deriv (hankel n t)) = moment (weight (n:=n) t) total 2 := by
    rw [h1]; exact funext fun z => ((joint_tilts n ht).deriv 1 z).deriv
  have h := ((moment_sum n ht s 2).sub ((moment_sum n ht s 1).mul_right (2*a))).add
    ((law_sum n ht s).mul_right (a^2))
  unfold R
  rw [h2,h1]
  convert h using 1 <;> try rfl
  · funext m
    rw [mean,(law_mean n ht s).tsum_eq,S_eq]
    dsimp only [a];ring
  · dsimp only [a];ring

theorem variance_eq (n : ℕ) (ht : 0 < t) (s : ℝ) : variance n t s = R n t s :=
  (centered n ht s).tsum_eq
end
end HeatKernel.FirstFoot.Ensemble
