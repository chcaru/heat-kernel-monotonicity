/-
The normalized winding expansion equals the Weyl spectral series
for all traceless turns, at all multiplicities and at every positive time.
-/
import FirstFoot.WeylKernel

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {T : ℝ} {u : Vec n}

theorem sector_sum (ht : 0 < T) (u : Vec n) (h : ℤ) :
    HasSum (fun m : Fiber n h => summand (π^2/T) u m.val)
      (((n.factorial:ℂ) * ((undo n (π^2/T) h:ℂ) * slice T u h)) /
       multiplier (π^2/T) u) := by
  have he := ((orbit_sum ht u h).mul_left (undo n (π^2/T) h:ℂ)).div_const (multiplier (π^2/T) u)
  rw [mul_left_comm (undo n (π^2/T) h:ℂ)] at he
  refine he.congr_fun fun m => ?_
  apply (eq_div_iff (multiplier_ne _ _)).mpr
  rw [mul_comm,spectral_identity,m.property]

theorem trace_identity (hn : 0 < n) (ht : 0 < T) (hu : ∑ i, u i = 0) :
    multiplier (π^2/T) u * Weyl.kernel (π^2/T) u =
      n * (prefactor n T:ℂ) * levels T u 0 := by
  have hs (h : ℤ) : sector (π^2/T) u h =
      ((n.factorial:ℂ) * ((undo n (π^2/T) h:ℂ) * slice T u h)) /
      multiplier (π^2/T) u := (sector_sum ht u h).tsum_eq
  rw [Weyl.kernel]
  simp only [hs,← sum_div,← mul_sum,extract hn ht hu]
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hm := multiplier_ne (π^2/T) u
  field_simp

theorem poisson (hn : 0 < n) (ht : 0 < T) (hu : ∑ i, u i = 0) :
    Weyl.kernel (π^2/T) u = (wrap T u / Turns.scale n T:ℝ) := by
  apply mul_left_cancel₀ (multiplier_ne (π^2/T) u)
  rw [trace_identity hn ht hu,multiplier,← scale_identity hn ht,wrap,levels]
  have hs : Turns.scale n T ≠ 0 := (Turns.scale_pos hn ht).ne'
  have hN := normal_ne u
  simp only [← Complex.ofReal_natCast,← Complex.ofReal_mul,Complex.ofReal_inj]
  field_simp

theorem reciprocal {t : ℝ} (ht : 0 < t) : π^2/(π^2/t) = t := by
  have hp := pi_ne_zero
  field_simp

theorem summable {t : ℝ} (ht : 0 < t) (u : Vec n) (h : ℤ) :
    Summable (fun m : Fiber n h => summand t u m.val) := by
  have hs := (sector_sum (show 0 < π^2/t by positivity) u h).summable
  rw [reciprocal ht] at hs
  exact hs

theorem heat_eq (hn : 0 < n) {t : ℝ} (ht : 0 < t) (hu : ∑ i, u i = 0) :
    Weyl.kernel t u = (wrap (π^2/t) u / Turns.scale n (π^2/t):ℝ) := by
  have he := poisson hn (show 0 < π^2/t by positivity) hu
  rw [reciprocal ht] at he
  exact he

end
end HeatKernel.FirstFoot.Weyl
