/-
Termwise second derivatives for the shifted determinant and its Casimir-weighted version.
-/
import ClassicalGroups.RealSpectrum

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.FirstFoot.Ensemble
noncomputable section

open Winding Wronskians

variable {n : ℕ} {z t s : ℝ}


variable {p : ℕ}

theorem first_series (b : Fin n) (ht : 0 < t) (hp : p ≤ 1) (s : ℝ) :
    HasDerivAt (realE n p t)
      (∑' k, -(harmonic n p t k * speed k) * sin (speed k*s)) s := by
  rw [show realE n p t = fun x => ∑' k, harmonic n p t k * cos (speed k*x) from
    funext fun x => (harmonic_fourier b ht hp x).tsum_eq.symm]
  refine hasDerivAt_tsum (g := fun k x => harmonic n p t k * cos (speed k*x))
    (g' := fun k x => -(harmonic n p t k * speed k)*sin (speed k*x))
    (harmonic_summable (Fin.pos b) ht p 1).norm ?_ ?_ (harmonic_fourier b ht hp 0).summable s
  · intro k x
    exact (((hasDerivAt_id' x).const_mul _).cos.const_mul _).congr_deriv (by ring)
  intro k x
  rw [pow_one,norm_mul,norm_neg]
  exact mul_le_of_le_one_right (norm_nonneg _) (abs_sin_le_one _)

theorem second_series (b : Fin n) (ht : 0 < t) (hp : p ≤ 1) (s : ℝ) :
    HasSum (fun k => harmonic n p t k * (k:ℝ)^2 * cos (speed k*s))
      (-deriv (deriv (realE n p t)) s / (4*π^2)) := by
  let d := fun k x => -(harmonic n p t k * speed k)*sin (speed k*x)
  let e := fun k x => -(harmonic n p t k * speed k^2)*cos (speed k*x)
  have he (k : ℤ) (x : ℝ) : ‖e k x‖ ≤ ‖harmonic n p t k * speed k^2‖ := by
    unfold e
    rw [norm_mul,norm_neg]
    exact mul_le_of_le_one_right (norm_nonneg _) (abs_cos_le_one _)
  have hh : HasDerivAt (deriv (realE n p t)) (∑' k, e k s) s := by
    rw [show deriv (realE n p t) = fun x => ∑' k, d k x from
      funext fun x => (first_series b ht hp x).deriv]
    apply hasDerivAt_tsum (g := d) (g' := e) (y₀ := 0)
      (harmonic_summable (Fin.pos b) ht p 2).norm _ he _ s
    · intro k x
      exact (((hasDerivAt_id' x).const_mul _).sin.const_mul _).congr_deriv (by unfold e;ring)
    · simp [d]
  rw [hh.deriv]
  have h : Summable (fun k => e k s) :=
    (harmonic_summable (Fin.pos b) ht p 2).norm.of_norm_bounded fun k => he k s
  apply (h.hasSum.neg.div_const _).congr_fun
  intro k;unfold e speed
  field_simp
  ring


theorem fold_series {f : ℤ → ℝ} {a : ℝ} (hf : HasSum f a) (he : ∀ k, f (-k) = f k) :
    HasSum (fun k : ℕ => f (k+1:ℕ)) ((a - f 0)/2) := by
  have h := hf.nat_add_neg.div_const 2
  have hh : HasSum (fun k : ℕ => f k) ((a + f 0)/2) :=
    h.congr_fun fun k => by rw [he];ring
  convert (hasSum_nat_add_iff' 1).mpr hh using 1 <;> try rfl
  simp;ring


theorem zero_sum (b : Fin n) (ht : 0 < t) (hp : p ≤ 1) :
    HasSum (fun k : ℕ => harmonic n p t (k+1:ℕ))
      ((realE n p t 0-amplitude n p t 0)/2) := by
  have hh : HasSum (harmonic n p t) (realE n p t 0) := by
    simpa only [mul_zero,cos_zero,mul_one] using harmonic_fourier b ht hp 0
  simpa only [harmonic_zero] using fold_series hh (harmonic_even (Fin.pos b) ht p)

theorem square_sum (b : Fin n) (ht : 0 < t) (hp : p ≤ 1) :
    HasSum (fun k : ℕ => harmonic n p t (k+1:ℕ)*((k:ℝ)+1)^2)
      (-deriv (deriv (realE n p t)) 0 / (8*π^2)) := by
  have hh := second_series b ht hp 0
  simp only [mul_zero,cos_zero,mul_one] at hh
  have h := fold_series hh fun k => by simp [harmonic_even (Fin.pos b) ht]
  push_cast at h
  convert h using 1 <;> try rfl
  ring
end
end HeatKernel.FirstFoot.Ensemble
