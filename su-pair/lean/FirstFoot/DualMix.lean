/-
The interpolated rows remain absolutely convergent Gaussian series.
-/
import FirstFoot.DualBasis

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace DualHeat

open Gaussian Wronskians ThetaRows Parabolic
open Complex (I)

variable {n : ℕ} {t : ℝ}

def character (n r : ℕ) (y v : ℝ) (l : ℤ) :=
  (xi n l)^r * Complex.exp (xi n l * (y-v:ℝ))

def ratio (i : Fin n) (t : ℝ) (l : ℤ) := bell n t l / bell n t i.val

def piece (i : Fin n) (r : ℕ) (y t v : ℝ) (l : ℤ) : ℂ :=
  (ratio i t l:ℂ) * (cardinal i l * character n r y v l)

theorem split_piece (i : Fin n) (r : ℕ) (y t v : ℝ) (l : ℤ) :
    piece i r y t v l = (bell n t i.val : ℂ)⁻¹ *
      ∑ k : Fin n, mix n i k * term n r (consecutive n k) y t v l := by
  simp only [piece,ratio,cardinal,character,term,Complex.ofReal_div,
    sum_mul,mul_sum]
  exact sum_congr rfl fun k _ => by ring

theorem mix_sum (i : Fin n) (r : ℕ) (y v : ℝ) (ht : 0 < t) :
    HasSum (piece i r y t v) ((bell n t i.val : ℂ)⁻¹ *
      ∑ k : Fin n, mix n i k * dual n r (consecutive n k) y t v) := by
  have hh (k : Fin n) := ((dual_sum n r (consecutive n k) y v ht).hasSum).mul_left (mix n i k)
  refine ((hasSum_sum (s := univ) (fun k _ => hh k)).mul_left _).congr_fun ?_
  exact fun l => split_piece i r y t v l

def normalized (a : Sites n) (t v : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.diagonal (fun i : Fin n => (bell n t i.val : ℂ)⁻¹) * (mix n * spectrum a t v)

theorem normalized_apply (a : Sites n) (ht : 0 < t) (v : ℝ) (i j : Fin n) :
    normalized a t v i j = ∑' l, piece i (a.r j) (a.y j) t v l := by
  rw [normalized,Matrix.diagonal_mul,Matrix.mul_apply]
  exact (mix_sum i _ _ _ ht).tsum_eq.symm

end DualHeat

end
end HeatKernel.FirstFoot
