/-
Multiplication by the ordinary Weyl denominator cancels the
factor n! in the spectral series. The result has scalar Fourier
coefficients indexed by lists modulo simultaneous translation.
-/
import FirstFoot.WeylPlain
import FirstFoot.WeylWeight

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

def series (t : ℝ) (u : Vec n) (h : ℤ) :=
  ∑' m : Fiber n h, weight t m.val * wave m.val u

theorem series_sum (ht : 0 < t) (u : Vec n) (h : ℤ) :
    HasSum (fun m : Fiber n h => weight t m.val * wave m.val u) (series t u h) := by
  apply Summable.hasSum
  refine Summable.of_norm_bounded (weight_sum (n := n) ht h).norm fun m => ?_
  simp [wave_norm]

theorem signed_wave (t : ℝ) (hu : ∑ i, u i = 0) (m : Fin n → ℤ) :
    (∑ p : Equiv.Perm (Fin n), weight t (m ∘ p) * wave (m ∘ p) u) =
      summand t u m * delta u := by
  rw [show summand t u m = weight t m * character u m by
      unfold summand weight; ring,mul_assoc,character_clear hu,alternant_sum,mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [weight_perm]
  ring

theorem series_sector (ht : 0 < t) (hu : ∑ i, u i = 0) (h : ℤ) :
    sector t u h * delta u = (n.factorial:ℂ) * series t u h := by
  have hp (p : Equiv.Perm (Fin n)) (_ : p ∈ univ) :
      HasSum (fun m : Fiber n h => weight t (m.val ∘ p) * wave (m.val ∘ p) u)
        (series t u h) := by
    have he := (permute p h).hasSum_iff.mpr (series_sum ht u h)
    exact he
  rw [sector,← tsum_mul_right]
  have he := (hasSum_sum hp).tsum_eq
  simpa only [signed_wave t hu,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul] using he

theorem kernel_clear (ht : 0 < t) (hu : ∑ i, u i = 0) :
    kernel t u * delta u = ∑ h : Fin n, series t u h.val := by
  have hf : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  simp only [kernel,div_mul_eq_mul_div,sum_mul,series_sector ht hu,← mul_sum,
    mul_div_cancel_left₀ _ hf]

end
end HeatKernel.FirstFoot.Weyl
