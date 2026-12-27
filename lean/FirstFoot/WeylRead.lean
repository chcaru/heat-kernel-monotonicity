/-
Recover every Fourier coefficient of the density times the
Weyl denominator by using the unique frequency representative.
-/
import FirstFoot.WeylRepresentatives
import FirstFoot.WeylTest

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open MeasureTheory

def scalarTest (b : Fin n) (t : ℝ) (p : Fin n → ℤ) (x : Vec n) :=
  kernel t (chart b x) * delta (chart b x) * conj (wave p (chart b x))

theorem scalar_int (b : Fin n) (ht : 0 < t) (p : Fin n → ℤ) :
    Integrable (scalarTest b t p) (cube n) := by
  unfold scalarTest
  simp only [kernel_clear ht (chart_sum b _),sum_mul]
  exact integrable_finsetSum _ (fun h _ => test_series_int b ht h.val p)

theorem scalar_integral (b : Fin n) (ht : 0 < t) (p : Fin n → ℤ) :
    (∫ x, scalarTest b t p x ∂cube n) = weight t p := by
  obtain ⟨k,m,hm,hw⟩ := representative b p
  simp only [scalarTest,kernel_clear ht (chart_sum b _),sum_mul]
  rw [integral_finsetSum _ (fun h _ => test_series_int b ht h.val p)]
  simp only [test_series_integral b ht]
  rw [sum_eq_single k]
  · rw [tsum_eq_single m,if_pos hm,hw]
    intro v hv
    exact if_neg (fun h => hv (Subtype.ext
      (representative_unique b k k v m (h.trans hm.symm)).2))
  · intro h _ hne
    have hno (v : Fiber n h.val) : relative b v.val ≠ relative b p :=
      fun he => hne (representative_unique b h k v m (he.trans hm.symm)).1
    simp only [if_neg (hno _),tsum_zero]
  · simp

def signedTest (b : Fin n) (t : ℝ) (p : Fin n → ℤ) (s : Equiv.Perm (Fin n)) (x : Vec n) :=
  ((Equiv.Perm.sign s:ℤ):ℂ) * scalarTest b t (p ∘ s) x

theorem signedTest_int (b : Fin n) (ht : 0 < t) (p : Fin n → ℤ)
    (s : Equiv.Perm (Fin n)) : Integrable (signedTest b t p s) (cube n) :=
  (scalar_int b ht (p ∘ s)).const_mul _

theorem signedTest_integral (b : Fin n) (ht : 0 < t) (p : Fin n → ℤ)
    (s : Equiv.Perm (Fin n)) :
    (∫ x, signedTest b t p s x ∂cube n) = weight t p := by
  have he : ((Equiv.Perm.sign s:ℤ):ℂ) * (Equiv.Perm.sign s:ℤ) = 1 := by
    rw [← Int.cast_mul,← Units.val_mul,Int.units_mul_self]
    simp
  simp only [signedTest,integral_const_mul,scalar_integral b ht,weight_perm,← mul_assoc,he,one_mul]

end
end HeatKernel.FirstFoot.Weyl
