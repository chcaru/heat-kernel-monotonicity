/-
Integer angle differences identify unoriented planes. The determinant tests parity.
-/
import PolarHeat.GrassmannOverlap

open Matrix Finset Real

namespace PolarHeat.Grassmann
noncomputable section

variable {i j : Three} {x y : Three → ℝ}

theorem aligned.integer (h : aligned x y) (i : Three) : ∃ b : ℤ, x i - y i = b := by
  obtain ⟨b,hb⟩ := Real.sin_eq_zero_iff.mp (h i)
  exact ⟨b,mul_left_cancel₀ pi_ne_zero (hb.symm.trans (mul_comm _ _))⟩

theorem aligned.parity (h : aligned x y) :
    ((axes x)ᵀ * axes y).det = 1 ↔ ∃ b : ℤ, ∑ i, (x i - y i) = 2 * b := by
  rw [overlap,det_diagonal]
  have he : (∏ i, cos (π*(x i-y i))) = cos (π*∑ i, (x i - y i)) := by
    rw [Fin.prod_univ_three,Fin.sum_univ_three,mul_add,mul_add,cos_add,cos_add,h 1,h 2]
    ring
  rw [he,Real.cos_eq_one_iff]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,mul_left_cancel₀ pi_ne_zero (hn.symm.trans (by ring))⟩
  rintro ⟨n,hn⟩
  exact ⟨n,by rw [hn];ring⟩

theorem aligned_iff : Same (axes x) (axes y) ↔ aligned x y ∧
    ∃ b : ℤ, ∑ i, (x i - y i) = 2 * b := by
  constructor
  · intro e
    obtain ⟨ho,hd⟩ := mem_specialOrthogonalGroup_iff.mp (change_of_basis (axes_stiefel x) e)
    have h := align_iff.mp ho
    exact ⟨h,h.parity.mp hd⟩
  rintro ⟨h,hb⟩
  exact ⟨_,mem_specialOrthogonalGroup_iff.mpr ⟨align_iff.mpr h,h.parity.mpr hb⟩,align_recover h⟩

end
end PolarHeat.Grassmann
