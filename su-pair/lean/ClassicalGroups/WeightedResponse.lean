/-
Central Fourier response after Casimir insertion, at the scale of the paper.
-/
import ClassicalGroups.RealSecond

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


def standard (n : ℕ) (t : ℝ) := normalization n t * H n t 0
def inserted (n : ℕ) (t : ℝ) := moment (tiltedC (n:=n) t) (S 0) 0

theorem standard_pos (hn : 0 < n) (ht : 0 < t) : 0 < standard n t := by
  have := H_pos n ht 0
  have := Weyl.factorials_pos n
  unfold standard normalization
  positivity

theorem inserted_zero (hn : 0 < n) (ht : 0 < t) : inserted n t 0 = C n t := by
  exact ((C_sum hn ht).congr_fun (g := term (tiltedC (n:=n) t) (S 0) 0 0)
    fun m => by simp [term]).tsum_eq

theorem weighted_eq (ht : 0 < t) (n : ℕ) :
    realE n 1 t =
      fun s => standard n t * (exp (-t*n*s^2) * inserted n t (-2*t*s)) := by
  ext s
  have he : E n 1 t (s:ℂ) =
      ((standard n t * (exp (-t*n*s^2) * inserted n t (-2*t*s)):ℝ):ℂ) := by
    rw [E,inserted,moment,← tsum_mul_left,← tsum_mul_left,← tsum_mul_left,Complex.ofReal_tsum]
    apply tsum_congr
    intro m
    rw [weighted_gaussian,← Complex.ofReal_mul,Complex.ofReal_inj,mass_tilt t s]
    simp only [term,pow_zero,mul_one,tiltedC,law,standard,normalization,tiltMass]
    have := H_pos n ht 0
    field_simp
  exact congrArg Complex.re he

theorem weighted_zero (hn : 0 < n) (ht : 0 < t) :
    realE n 1 t 0 = standard n t * C n t := by
  simp [weighted_eq ht,inserted_zero hn ht]

theorem square_factor (a : ℝ) :
    J 1 (fun s => exp (a*s^2)) = 0 ∧ J 2 (fun s => exp (a*s^2)) = 2*a := by
  let f := fun s : ℝ => exp (a*s^2)
  have he : deriv f = fun s => exp (a*s^2)*(a*(2*s)) := by
    funext s
    convert ((((hasDerivAt_id' s).pow 2).const_mul a).exp).deriv using 1 <;> simp [f]
  change J 1 f = 0 ∧ J 2 f = 2*a
  rw [J,iteratedDeriv_one,J,iteratedDeriv_succ,iteratedDeriv_one,he]
  simp only [mul_zero,zero_pow (by decide : 2 ≠ 0)]
  rw [deriv_fun_mul (by fun_prop) (by fun_prop)]
  simp
  ring


theorem weighted_second (hn : 2 ≤ n) (ht : 0 < t) :
    deriv (deriv (realE n 1 t)) 0 =
      standard n t * (-2*n*t*C n t + 4*t^2*mixed n t) := by
  have h : 0 < n := by omega
  let f := fun s : ℝ => exp (-t*n*s^2)
  let g := fun s : ℝ => inserted n t (-2*t*s)
  have hf : ContDiff ℝ ∞ f := by unfold f;fun_prop
  have hc : ContDiff ℝ ∞ (inserted n t) := (weighted_tilts h ht).smooth 0
  have hg : ContDiff ℝ ∞ g := hc.comp (contDiff_const.mul contDiff_id)
  have hj : J 2 (inserted n t) = mixed n t :=
    (tilted_jet (weighted_tilts h ht) 2).unique (mixed_sum hn ht)
  have he : J 2 g = (-2*t)^2*mixed n t := by
    rw [← hj,J,J,iteratedDeriv_comp_const_mul (lower_order hc 2)]
    simp only [mul_zero]
  have h0 : J 0 g = C n t := by simp [J,g,inserted_zero h ht]
  have h1 : J 0 f = 1 := by simp [J,f]
  have h2 : J 2 (fun s => f s * g s) =
      ∑ i ∈ range (2+1), ↑(Nat.choose 2 i) * J i f * J (2-i) g :=
    iteratedDeriv_fun_mul (finite_smooth hf) (finite_smooth hg)
  have hi : J 1 f = 0 := (square_factor _).1
  have hi' : J 2 f = 2*(-t*n) := (square_factor _).2
  norm_num [sum_range_succ,h0,h1,hi,hi',he] at h2
  rw [show deriv (deriv (realE n 1 t)) 0 = J 2 (realE n 1 t) by
    rw [J,iteratedDeriv_succ,iteratedDeriv_one],weighted_eq ht,J_mul (hf.mul hg),h2]
  ring
end
end HeatKernel.FirstFoot.Ensemble
