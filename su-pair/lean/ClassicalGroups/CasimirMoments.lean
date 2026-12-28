/-
The unscaled Casimir expectation and its exact covariance with the squared sum.
-/
import ClassicalGroups.TiltQuartic

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


open Weyl

theorem S_total (m : Config n) : S 0 m = (↑(∑ i, m i):ℝ) + n*y n 0 := by
  simp [S_eq,total,coord]

theorem centered_cost (hn : 0 < n) (s : ℝ) (m : Config n) :
    casimir m = Q s m - S s m^2/n - rhoSq n := by
  have he : S s m = (↑(∑ i, m i):ℝ) + n*y n s := by simp [S_eq,total,coord]
  rw [Q_eq,he,casimir]
  have hh : qsum m = squares m := by simp [qsum,squares,coord]
  rw [hh];field_simp;ring

def C (n : ℕ) (t : ℝ) := energy n t 0 - R n t 0/n - rhoSq n
def bump (n : ℕ) (t : ℝ) :=
  (1-1/(n:ℝ))*R (n+1) t (1/2) - (1+1/(n:ℝ))*R (n-1) t (1/2)
def mixed (n : ℕ) (t : ℝ) := R n t 0*(C n t + bump n t)
def tiltedC (t : ℝ) (m : Config n) := law t 0 m * casimir m

theorem C_sum (hn : 0 < n) (ht : 0 < t) : HasSum (tiltedC (n:=n) t) (C n t) := by
  have h := ((symmetric_zero.energy_sum ht n).sub ((symmetric_zero.squares ht n).div_const
    (n:ℝ))).sub ((law_sum n ht 0).mul_right (rhoSq n))
  rw [one_mul] at h
  exact h.congr_fun fun m => by rw [tiltedC,centered_cost hn 0];ring

theorem mixed_sum (hn : 2 ≤ n) (ht : 0 < t) :
    HasSum (fun m : Config n => tiltedC t m * S 0 m^2) (mixed n t) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' hn
  have h := ((cov_Q ht j).sub ((fourth_sum ht (j+1)).div_const (↑(j+2:ℕ):ℝ))).sub
    ((symmetric_zero.squares ht (j+2)).mul_right (rhoSq (j+2)))
  convert h using 1 <;> try rfl
  · funext m
    rw [tiltedC,centered_cost (show 0 < j+2 by omega) 0]
    ring
  simp only [mixed,C,bump,show j+2-1=j+1 by omega]
  ring


theorem tilted_nonneg (hn : 2 ≤ n) (ht : 0 < t) (m : Config n) : 0 ≤ tiltedC t m := by
  by_cases h : Transitions.size m = 0
  · simp [tiltedC,law,mass,volume_eq,h]
  exact mul_nonneg (law_pos ht _ m) (Transitions.energy_nonneg hn h)

theorem weighted_gaussian (t s : ℝ) (m : Config n) :
    gaussian 1 t s m =
      ((exp (t*rhoSq n) / factorials n ^ 2 * mass t s m * casimir m:ℝ):ℂ) := by
  rw [Complex.ofReal_mul,← translate]
  simp only [gaussian,pow_zero,pow_one,one_mul]
  push_cast
  ring

theorem weighted_sum (hn : 0 < n) (ht : 0 < t) (s : ℝ) :
    Summable (fun m : Config n => mass t s m * casimir m) := by
  have h := (gaussian_sum hn ht s 1)
  have hs : Summable (fun m : Config n => exp (t*rhoSq n) / factorials n ^ 2 *
      (mass t s m * casimir m)) := by
    exact Complex.summable_ofReal.mp (h.congr fun m => by rw [weighted_gaussian,mul_assoc])
  have := factorials_pos n
  exact (summable_mul_left_iff (show exp (t*rhoSq n) / factorials n ^ 2 ≠ 0 by positivity)).mp hs

theorem weighted_tilts (hn : 0 < n) (ht : 0 < t) : AllTilts (tiltedC (n:=n) t) (S 0) := by
  intro z
  obtain ⟨s,rfl⟩ : ∃ s : ℝ, -2*t*s = z := ⟨z/(-2*t),by field_simp⟩
  apply ((weighted_sum hn ht s).mul_left (exp (t*n*s^2)/H n t 0)).congr
  intro m
  rw [mass_tilt t s,tiltMass,tiltedC,law,neg_mul,neg_mul,exp_neg]
  have := H_pos n ht 0
  field_simp
end
end HeatKernel.FirstFoot.Ensemble
