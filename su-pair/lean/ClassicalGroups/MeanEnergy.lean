/-
The time derivative of a log determinant as a quadratic mean on a symmetric lattice.
-/
import ClassicalGroups.SymmetricMean

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


def energy (n : ℕ) (t s : ℝ) :=
  unshifted n t (tilt n t s) - n*y n s^2

theorem expected_qsum (n : ℕ) (ht : 0 < t) (s : ℝ) :
    HasSum (fun m : Config n => law t s m * qsum m) (unshifted n t (tilt n t s)) := by
  apply ((quad_sum n ht (tilt n t s)).div_const _).congr_fun
  intro m
  simp only [law_eq,insert,terms,bundle,weight,qsum];ring

theorem Q_eq (m : Config n) (s : ℝ) :
    Q s m = qsum m + 2*y n s*S s m - n*y n s^2 := by
  simp only [Q,qsum,S_eq,total,add_sq,show ∀ i, 2*coord (m i)*y n s = 2*y n s*coord (m i)
    from fun i => by ring,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  ring

theorem Symmetric.energy_sum (hs : Symmetric s) (ht : 0 < t) (n : ℕ) :
    HasSum (fun m : Config n => law t s m * Q s m) (energy n t s) := by
  have h1 : HasSum (fun m : Config n => law t s m * S s m) 0 := by
    rw [← hs.mean_zero ht n];exact (law_mean n ht s).summable.hasSum
  have hh := ((expected_qsum n ht s).add (h1.mul_left (2*y n s))).sub
    ((law_sum n ht s).mul_left (n*y n s^2))
  rw [mul_zero,add_zero,mul_one] at hh
  exact hh.congr_fun fun m => by rw [Q_eq];ring

theorem Q_nn (s : ℝ) (m : Config n) : 0 ≤ Q s m := sum_nonneg fun _ _ => sq_nonneg _

theorem Symmetric.H_time (hs : Symmetric s) (ht : 0 < t) (n : ℕ) :
    HasDerivAt (fun r => H n r s) (-energy n t s * H n t s) t := by
  apply (laplace_time (Q_nn s) (U := volume (n:=n)) (Y := fun r => H n r s)
    (fun r hr => mass_sum n hr s) ht).congr_deriv
  rw [neg_mul]
  congr 1
  refine (((hs.energy_sum ht n).mul_right (H n t s)).congr_fun ?_).tsum_eq
  intro m
  rw [law,insert,terms,← mass]
  have := H_pos n ht s
  field_simp

theorem Symmetric.L_time (hs : Symmetric s) (ht : 0 < t) (n : ℕ) :
    HasDerivAt (fun r => L n r s) (-energy n t s) t :=
  ((hs.H_time ht n).log (H_pos n ht s).ne').congr_deriv
    (mul_div_cancel_right₀ _ (H_pos n ht _).ne')

theorem energy_step (hs : Symmetric s) (hs' : Symmetric (s+1/2)) (ht : 0 < t) (n : ℕ) :
    energy (n+2) t (s+1/2) - energy (n+1) t s =
      R (n+2) t (s+1/2) + R (n+1) t s := by
  have he : y (n+2) (s+1/2) = y (n+1) s := by simp [y]; ring
  have he' : tilt (n+2) t (s+1/2) = tilt (n+1) t s := by rw [tilt,tilt,he]
  have h := adjacent ht n (tilt (n+1) t s)
  have ha := hs'.raw_two ht (n+2)
  have hb := hs'.raw_one ht (n+2)
  rw [he,he'] at ha hb
  rw [ha,hb,hs.raw_one ht,hs.raw_two ht] at h
  unfold energy
  rw [he,he']
  push_cast at h ⊢
  linarith only [h]
end
end HeatKernel.FirstFoot.Ensemble
