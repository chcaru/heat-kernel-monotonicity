/-
Absolute summability after removing the character. At the identity
the spectral mass contains the square of the signed dimension. Its
numerator is an integer, which is enough for the bound.
-/
import FirstFoot.WeylDensity

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

def weight (t : ℝ) (m : Fin n → ℤ) := dimension m * (exp (-t * casimir m):ℂ)

theorem weight_perm (t : ℝ) (m : Fin n → ℤ) (p : Equiv.Perm (Fin n)) :
    weight t (m ∘ p) = ((Equiv.Perm.sign p:ℤ):ℂ) * weight t m := by
  have hs : squares (m ∘ p) = squares m := Equiv.sum_comp p (fun i => (m i:ℝ)^2)
  have hv : vandermonde (m ∘ p) = ((Equiv.Perm.sign p:ℤ):ℂ) * vandermonde m :=
    Matrix.det_permute' p (Matrix.of fun i j => (m j:ℂ)^(consecutive n i))
  simp only [weight,dimension,casimir,hv,hs,Function.comp_apply,Equiv.sum_comp p m]
  ring

theorem weight_shift (t : ℝ) (m : Fin n → ℤ) (c : ℤ) :
    weight t (fun i => m i - c) = weight t m := by
  have hs : squares (fun i => m i - c) =
      squares m - 2*c*(∑ i, (m i:ℝ)) + n*(c:ℝ)^2 := by
    unfold squares
    simp only [Int.cast_sub,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← Finset.sum_mul,
      ← Finset.mul_sum]
    ring
  have hc : casimir (fun i => m i - c) = casimir m := by
    unfold casimir
    rw [hs,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    by_cases hz : n = 0
    · subst n
      simp
    push_cast
    field_simp
    ring
  have hd : dimension (fun i => m i - c) = dimension m := by
    simp only [dimension,vandermonde_product,Int.cast_sub,sub_sub_sub_cancel_right]
  rw [weight,weight,hd,hc]

theorem weight_bound (t : ℝ) (m : Fin n → ℤ) :
    ‖weight t m‖ ≤ factorials n * ‖summand t 0 m‖ := by
  have he : summand t 0 m = dimension m * weight t m := by
    rw [summand,character_origin,weight,mul_assoc]
  rw [he,norm_mul,← mul_assoc]
  by_cases hv : vandermonde m = 0
  · simp [weight,dimension,hv]
  refine le_mul_of_one_le_left (norm_nonneg _) ?_
  have hf := factorials_pos n
  rw [dimension,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hf,
    mul_div_cancel₀ _ hf.ne']
  let z := ∏ i, ∏ j ∈ Ioi i, (m i - m j)
  have hz : vandermonde m = (z:ℂ) := by
    simp only [z,vandermonde_product,Int.cast_prod,Int.cast_sub]
  rw [hz,Complex.norm_intCast]
  have hn : z ≠ 0 := by intro h; exact hv (by rw [hz,h,Int.cast_zero])
  exact_mod_cast Int.one_le_abs hn

theorem weight_sum (ht : 0 < t) (h : ℤ) :
    Summable (fun m : Fiber n h => weight t m.val) :=
  Summable.of_norm_bounded ((summable ht (0 : Vec n) h).norm.mul_left (factorials n))
    (fun m => weight_bound t m.val)

end
end HeatKernel.FirstFoot.Weyl
