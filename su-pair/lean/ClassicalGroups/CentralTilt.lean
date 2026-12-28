/-
The common lattice tilt, with or without insertion of the Casimir.
-/
import ClassicalGroups.VarianceFlow

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


def tiltMass (t s : ℝ) (m : Config n) := mass t 0 m * exp (s*S 0 m)

theorem shift_cost (s : ℝ) (m : Config n) : Q s m = Q 0 m + 2*s*S 0 m + n*s^2 := by
  have he (i : Fin n) : (coord (m i)+y n s)^2 =
      (coord (m i)+y n 0)^2 + 2*s*(coord (m i)+y n 0) + s^2 := by unfold y;ring
  simp only [Q,he,sum_add_distrib,← mul_sum,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,S]

theorem mass_tilt (t s : ℝ) (m : Config n) :
    mass t s m = exp (-t*n*s^2) * tiltMass t (-2*t*s) m := by
  unfold tiltMass mass
  rw [shift_cost]
  simp only [mul_assoc,← exp_add]
  rw [mul_left_comm _ (volume m),← exp_add]
  congr 2
  ring

theorem mass_tilt_sum (ht : 0 < t) (n : ℕ) (s : ℝ) :
    HasSum (tiltMass (n:=n) t (-2*t*s)) (exp (t*n*s^2)*H n t s) := by
  refine ((mass_sum n ht s).mul_left _).congr_fun fun m => ?_
  rw [mass_tilt t s,← mul_assoc,← exp_add];ring_nf;simp

theorem mass_tilts (ht : 0 < t) (n : ℕ) : AllTilts (mass (n:=n) t 0) (S 0) := by
  intro z
  have h := mass_tilt_sum ht n (z/(-2*t))
  rw [mul_div_cancel₀ _ (by positivity : -2*t ≠ 0)] at h
  exact h.summable

theorem law_tilts (ht : 0 < t) (n : ℕ) : AllTilts (law (n:=n) t 0) (S 0) := by
  intro z
  refine ((mass_tilts ht n z).div_const (H n t 0)).congr fun m => ?_
  rw [law,div_mul_eq_mul_div]

theorem tilted_jet {w : Config n → ℝ} (h : AllTilts w (S 0)) (k : ℕ) :
    HasSum (fun m => w m*S 0 m^k) (J k (moment w (S 0) 0)) := by
  have he (r p : ℕ) : iteratedDeriv r (moment w (S 0) p) = moment w (S 0) (p+r) := by
    induction r with
    | zero => simp
    | succ r ih => rw [iteratedDeriv_succ,ih];exact funext fun z => (h.deriv (p+r) z).deriv
  rw [J,he,zero_add]
  exact (h.sum k 0).hasSum.congr_fun fun m => by simp [term]

def A (n : ℕ) (t : ℝ) := moment (law (n:=n) t 0) (S 0) 0
def G (n : ℕ) (t s : ℝ) := t*n*s^2 + L n t s - L n t 0

theorem A_eq (ht : 0 < t) (n : ℕ) :
    (fun s => A n t (-2*t*s)) = fun s => exp (G n t s) := by
  ext s
  rw [G,L,L,exp_sub,exp_add,exp_log (H_pos n ht s),exp_log (H_pos n ht 0)]
  apply HasSum.tsum_eq
  refine ((mass_tilt_sum ht n s).div_const _).congr_fun fun m => ?_
  simp only [term,pow_zero,mul_one,law,tiltMass,div_mul_eq_mul_div]
end
end HeatKernel.FirstFoot.Ensemble
