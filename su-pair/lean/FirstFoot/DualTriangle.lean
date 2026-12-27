/-
Leibniz' rule gives a triangular change of basis in the spatial rows.
-/
import FirstFoot.DualDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace DualHeat

open Gaussian Wronskians ThetaRows Parabolic
open Complex (I)

variable {t : ℝ}

def spatial (n r : ℕ) (y t v : ℝ) : ℂ := column n y t (2*t*v) r 0

theorem spatial_iter (n r k : ℕ) (ht : 0 < t) (y : ℝ) :
    iteratedDeriv k (spatial n r y t) = fun v =>
      ((2*t:ℝ):ℂ)^k * (column n y t (2*t*v) r k : ℂ) := by
  induction k with
  | zero => simp; rfl
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    funext v
    have hd := ((shift_space n y ht (2*t*v) r k).comp v
      ((hasDerivAt_id' v).const_mul (2*t))).ofReal_comp
    refine (hd.const_mul (((2*t:ℝ):ℂ)^k)).congr_deriv ?_ |>.deriv
    rw [mul_one,pow_succ]
    push_cast
    ring

theorem spatial_smooth (n r k : ℕ) (ht : 0 < t) (y : ℝ) :
    ContDiff ℝ k (spatial n r y t) := by
  have hd (a : ℕ) : Differentiable ℝ (iteratedDeriv a (spatial n r y t)) := by
    rw [spatial_iter n r a ht]
    intro v
    exact (((shift_space n y ht (2*t*v) r a).comp v
      ((hasDerivAt_id' v).const_mul (2*t))).ofReal_comp.const_mul _).differentiableAt
  exact contDiff_iff_iteratedDeriv.mpr ⟨fun a _ => (hd a).continuous,fun a _ => hd a⟩

theorem dual_iter (n r k : ℕ) (ht : 0 < t) (y : ℝ) :
    iteratedDeriv k (dual n r 0 y t) = dual n r k y t := by
  induction k with
  | zero => exact iteratedDeriv_zero
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    exact funext fun v => (dual_space n r k ht y v).deriv

def change (t v : ℝ) (k j : ℕ) : ℂ :=
  k.choose j * ((2*t:ℝ):ℂ)^j * iteratedDeriv (k-j) (fun x => (weight t x : ℂ)) v

theorem relation (n r k : ℕ) (ht : 0 < t) (y v : ℝ) :
    dual n r k y t v = ∑ j ∈ range (k+1), change t v k j * column n y t (2*t*v) r j := by
  have he : dual n r 0 y t = fun x => spatial n r y t x * (weight t x:ℂ) := by
    funext x
    rw [mul_comm,← poisson_turn n r ht]
    rfl
  have hc : ContDiff ℝ k (fun x => (weight t x:ℂ)) := by
    unfold weight
    exact Complex.ofRealCLM.contDiff.comp (f := fun x : ℝ => √(t/π)*exp (-t*x^2)) (by fun_prop)
  rw [← dual_iter n r k ht,he,iteratedDeriv_fun_mul (spatial_smooth n r k ht y).contDiffAt
    hc.contDiffAt]
  refine sum_congr rfl fun j _ => ?_
  rw [spatial_iter n r j ht]
  unfold change
  ring

end DualHeat

end
end HeatKernel.FirstFoot
