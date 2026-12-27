/-
Recover every fixed-total slice from the finite Fourier transform of
the reduced winding levels. Both expansions converge absolutely.
-/
import FirstFoot.WeylSlices
import FirstFoot.WeylCenter

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {T : ℝ} {u : Vec n}

def discrete (T : ℝ) (u : Vec n) (h : ℤ) :=
  ∑ j : Fin n, (residue T u j:ℂ) * oscillation h (j.val/(n:ℝ))

def damp (B : ℝ) (h : ℤ) : ℝ := exp (-(π^2/B)*(h:ℝ)^2)

theorem simple_wave {B : ℝ} (hb : 0 < B) (y v : ℝ) :
    HasSum (fun h => (damp B h:ℂ) * oscillation h y * oscillation (-h) v)
      (DualHeat.dual 0 0 0 y B v) := by
  refine (DualHeat.dual_sum 0 0 0 y v hb).hasSum.congr_fun fun h => ?_
  rw [mul_assoc,← osc_sub]
  simp [oscillation,DualHeat.term,xi_zero,DualHeat.bell,DualHeat.freq,damp]

theorem discrete_sum (hn : 0 < n) (ht : 0 < T) (hu : ∑ i, u i = 0) (v : ℝ) :
    HasSum (fun h => ((prefactor n T:ℂ) * damp (n*T) h * discrete T u h) *
      oscillation (-h) v) (transformed T u v).det := by
  have hj (j : Fin n) (_ : j ∈ univ) :=
    (simple_wave (show 0 < (n:ℝ)*T by positivity) (j.val/(n:ℝ)) v).mul_left (residue T u j:ℂ)
  rw [center hn ht hu]
  refine ((hasSum_sum hj).mul_left _).congr_fun fun h => ?_
  simp only [discrete,mul_sum,sum_mul]
  exact sum_congr rfl fun i _ => by ring

theorem slice_eq (hn : 0 < n) (ht : 0 < T) (hu : ∑ i, u i = 0) (h : ℤ) :
    slice T u h = (prefactor n T:ℂ) * damp (n*T) h * discrete T u h :=
  (recover (slice_sum ht u) h).symm.trans (recover (discrete_sum hn ht hu) h)

theorem remove_damp (hn : 0 < n) (ht : 0 < T) (hu : ∑ i, u i = 0) (h : ℤ) :
    (exp ((π^2/T)*(h:ℝ)^2/n):ℂ) * slice T u h =
      (prefactor n T:ℂ) * discrete T u h := by
  have he : (π^2/T)*(h:ℝ)^2/n + -(π^2/(n*T))*(h:ℝ)^2 = 0 := by
    have hz : (n:ℝ) ≠ 0 := by positivity
    field_simp
    ring
  rw [slice_eq hn ht hu,damp,← mul_assoc,mul_left_comm _ (prefactor n T:ℂ),
    ← Complex.ofReal_mul (exp _) (exp _),← exp_add,he,exp_zero,Complex.ofReal_one,mul_one]

end
end HeatKernel.FirstFoot.Weyl
