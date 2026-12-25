/-
Integral powers of the dual frequencies isolate the leading Gaussian for each row.
-/
import FirstFoot.SlopeBasis

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace SlopeLimit

open IntegerLaw ThetaRows Gaussian Wronskians RayCount Laurent Contour Sampling DualHeat
open Complex (I)

variable {n : ℕ} {t : ℝ}

def decay (i : Fin n) (t : ℝ) (l : ℤ) := bell (n-1) t l / bell (n-1) t i.val

def summand (i : Fin n) (r : ℕ) (y t v : ℝ) (l : ℤ) : ℂ :=
  (decay i t l:ℂ) * (isolate i l * character (n-1) r y v l)

theorem split_summand (i : Fin n) (r : ℕ) (y t v : ℝ) (l : ℤ) :
    summand i r y t v l = (bell (n-1) t i.val : ℂ)⁻¹ *
      ∑ k : Fin n, inverse n i k * term (n-1) r (consecutive n k) y t v l := by
  simp only [summand,decay,isolate,character,DualHeat.term,Complex.ofReal_div,
    sum_mul,mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem isolate_sum (i : Fin n) (r : ℕ) (y v : ℝ) (ht : 0 < t) :
    HasSum (summand i r y t v) ((bell (n-1) t i.val : ℂ)⁻¹ *
      ∑ k : Fin n, inverse n i k * dual (n-1) r (consecutive n k) y t v) := by
  have hh (k : Fin n) := ((dual_sum (n-1) r (consecutive n k) y v ht).hasSum).mul_left (inverse n i k)
  refine ((hasSum_sum (s := univ) (fun k _ => hh k)).mul_left _).congr_fun ?_
  exact fun l => split_summand i r y t v l

def interpolated (a : DualHeat.Sites n) (t v : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i : Fin n => (bell (n-1) t i.val : ℂ)⁻¹) * (inverse n * ordinary a t v)

theorem interpolated_apply (a : DualHeat.Sites n) (ht : 0 < t) (v : ℝ) (i j : Fin n) :
    interpolated a t v i j = ∑' l, summand i (a.r j) (a.y j) t v l := by
  rw [interpolated,Matrix.diagonal_mul,Matrix.mul_apply]
  exact (isolate_sum i _ _ _ ht).tsum_eq.symm

end SlopeLimit

end
end HeatKernel.FirstFoot
