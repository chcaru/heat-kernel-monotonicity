/-
The h-th Fourier coefficient in the common translation variable is
the sum over the dual integer vectors of total frequency h.
-/
import FirstFoot.WeylFourier

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {T : ℝ} {u : Vec n}

open DualHeat (term dual_sum)
open Complex (I)

def mode (T : ℝ) (u : Vec n) (m : Fin n → ℤ) :=
  (Matrix.of fun i j => term 0 (orders u j) (consecutive n i) (u j) T 0 (m j)).det

def slice (T : ℝ) (u : Vec n) (h : ℤ) :=
  ∑' m : Fiber n h, mode T u m.val

theorem xi_zero (k : ℤ) : DualHeat.xi 0 k = freq k := by
  simp [freq,DualHeat.xi,DualHeat.freq]

theorem term_split (r k : ℕ) (y T v : ℝ) (h : ℤ) :
    term 0 r k y T v h = oscillation (-h) v * term 0 r k y T 0 h := by
  simp only [DualHeat.term,xi_zero,sub_zero,← show oscillation h (y-v) =
      Complex.exp (freq h * ((y-v:ℝ):ℂ)) from rfl,
    ← show oscillation h y = Complex.exp (freq h * (y:ℂ)) from rfl,osc_sub]
  ring

theorem osc_sum (m : Fin n → ℤ) (v : ℝ) :
    ∏ j, oscillation (-(m j)) v = oscillation (-(∑ j, m j)) v := by
  simp only [oscillation,freq,← Complex.exp_sum,Int.cast_neg,Int.cast_sum,
    ← sum_mul,← mul_sum,sum_neg_distrib]

theorem mode_sum (ht : 0 < T) (u : Vec n) (v : ℝ) :
    HasSum (fun m : Fin n → ℤ => mode T u m * oscillation (-(∑ j, m j)) v)
      (transformed T u v).det := by
  refine (expand (A := transformed T u v)
    (a := fun i j => term 0 (orders u j) (consecutive n i) (u j) T v)
    (fun i j => (dual_sum 0 (orders u j) (consecutive n i) (u j) v ht).hasSum)).congr_fun ?_
  intro m
  rw [mul_comm,← osc_sum]
  simp only [term_split (v := v)]
  exact (Matrix.det_mul_row (fun j => oscillation (-(m j)) v)
    (Matrix.of fun i j => term 0 (orders u j) (consecutive n i) (u j) T 0 (m j))).symm

theorem mode_summable (ht : 0 < T) (u : Vec n) (h : ℤ) :
    Summable (fun m : Fiber n h => mode T u m.val) := by
  have hh : Summable (mode T u) := by simpa [osc_zero] using (mode_sum ht u 0).summable
  exact hh.subtype (fun m => ∑ j, m j = h)

theorem slice_sum (ht : 0 < T) (u : Vec n) (v : ℝ) :
    HasSum (fun h => slice T u h * oscillation (-h) v) (transformed T u v).det := by
  refine ((mode_sum ht u v).tsum_fiberwise (fun m => ∑ j, m j)).congr_fun fun h => ?_
  rw [slice,← tsum_mul_right]
  exact tsum_congr fun m => by rw [m.property]

end
end HeatKernel.FirstFoot.Weyl
