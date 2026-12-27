/-
Average one representative of each total frequency modulo n.
This extracts exactly the traceless sum at winding zero.
-/
import FirstFoot.WeylCoefficients
import FirstFoot.WeylAverage

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {T : ℝ} {u : Vec n}

theorem discrete_total (hn : 0 < n) (u : Vec n) (T : ℝ) :
    (∑ h : Fin n, discrete T u h.val) = (n:ℂ) * levels T u 0 := by
  letI : NeZero n := ⟨hn.ne'⟩
  simp only [discrete]
  rw [sum_comm]
  simp only [← mul_sum,average,mul_ite,mul_zero,sum_ite_eq',mem_univ,if_true,residue_zero]
  ring

def undo (n : ℕ) (t : ℝ) (h : ℤ) : ℝ := exp (t*(h:ℝ)^2/n)

theorem extract (hn : 0 < n) (ht : 0 < T) (hu : ∑ i, u i = 0) :
    (∑ h : Fin n, (undo n (π^2/T) h.val:ℂ) * slice T u h.val) =
      n * (prefactor n T:ℂ) * levels T u 0 := by
  simp only [undo,remove_damp hn ht hu,← mul_sum,discrete_total hn]
  ring

end
end HeatKernel.FirstFoot.Weyl
