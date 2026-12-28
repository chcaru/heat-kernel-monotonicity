/-
The standard matrix model of the complex projective plane, as rank-one orthogonal projections.
-/
import ClassicalGroups.TriangleBott

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Triangle
noncomputable section

open Turns Wronskians Weyl SmallRanks Geometric
open Transitions (space space_smooth space_ray second second_line scalar_hessian)

variable {t x y : ℝ} {P Q : SU 3} {X Y Z : Mat 3}

def Projective (E : Mat 3) : Prop := E.IsHermitian ∧ E*E=E ∧ E.rank = 1

def e (i : Fin 3) : Mat 3 := Matrix.diagonal (fun j => if j=i then 1 else 0)

theorem ad_mul (U : unitary (Mat 3)) (X Y : Mat 3) : ad U X * ad U Y = ad U (X*Y) := by
  simp only [ad_eq]
  rw [mul_assoc _ (star U.val),← mul_assoc (star U.val),← mul_assoc (star U.val),
    U.property.1,one_mul]
  simp only [mul_assoc]

theorem ad_product (U V : unitary (Mat 3)) (X : Mat 3) : ad U (ad V X) = ad (U*V) X := by
  change U.val * (V.val * X * star V.val) * star U.val =
    U.val * V.val * X * star (U.val * V.val)
  rw [star_mul]
  simp only [mul_assoc]

theorem ad_rank_le (U : unitary (Mat 3)) (X : Mat 3) : (ad U X).rank ≤ X.rank :=
  (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem projective_base (i : Fin 3) : Projective (e i) := by
  refine ⟨?_,?_,?_⟩
  · change star (e i) = _
    ext j k
    by_cases hj : j=k <;> simp [e,Matrix.star_apply,hj,Ne.symm]
  · rw [e,Matrix.diagonal_mul_diagonal]
    exact Matrix.diagonal_eq_diagonal_iff.mpr fun j => by split <;> simp
  rw [e,Matrix.rank_diagonal,Fintype.card_eq_one_iff]
  refine ⟨⟨i,by simp⟩,fun j => Subtype.ext ?_⟩
  simpa using j.property

theorem Projective.conj (h : Projective X) (U : unitary (Mat 3)) : Projective (ad U X) := by
  refine ⟨?_,by rw [ad_mul,h.2.1],?_⟩
  · have hh : star X = X := h.1
    change star (ad U X) = _
    rw [ad_eq,star_mul,star_mul,star_star,hh,mul_assoc]
  exact le_antisymm ((ad_rank_le U X).trans_eq h.2.2)
    (by simpa [back,h.2.2] using ad_rank_le (star U) (ad U X))

theorem e_permute (i : Fin 3) : ∃ V : unitary (Mat 3), e i = ad V (e 1) := by
  let p := Equiv.swap i (1:Fin 3)
  let V : unitary (Mat 3) := ⟨_,perm_unitary p⟩
  have he : e i * V.val = V.val * e 1 := by
    change _ * p.permMatrix ℂ = p.permMatrix ℂ * _
    rw [Equiv.Perm.permMatrix,PEquiv.mul_toMatrix_toPEquiv,PEquiv.toMatrix_toPEquiv_mul]
    ext j k
    simp only [Matrix.submatrix_apply,id_eq,e,Matrix.diagonal_apply,
      ← Equiv.apply_eq_iff_eq_symm_apply]
    by_cases h : p j=k
    · subst k
      have h1 : p j=1 ↔ j=i := by rw [Equiv.apply_eq_iff_eq_symm_apply]; simp [p]
      simp [h1]
    simp [h]
  exact ⟨V,by rw [ad_eq,← he,mul_assoc,V.property.2,mul_one]⟩

theorem projective_iff : Projective X ↔ ∃ U : unitary (Mat 3), X = ad U (e 1) := by
  refine ⟨?_,?_⟩
  · rintro ⟨h,h2,h3⟩
    let U : unitary (Mat 3) := h.eigenvectorUnitary
    let d : Fin 3 → ℂ := RCLike.ofReal ∘ h.eigenvalues
    have he : X = ad U (Matrix.diagonal d) := h.spectral_theorem
    have he' : ad (star U) X = Matrix.diagonal d := by rw [he,back]
    have hs : Matrix.diagonal d * Matrix.diagonal d = Matrix.diagonal d := by
      rw [← he',ad_mul,h2]
    rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_eq_diagonal_iff] at hs
    have hr : (Matrix.diagonal d).rank = 1 := le_antisymm
      (by rw [← he']; exact (ad_rank_le _ _).trans_eq h3)
      (by rw [← h3]; exact he ▸ ad_rank_le _ _)
    rw [Matrix.rank_diagonal,Fintype.card_eq_one_iff] at hr
    obtain ⟨i,hi⟩ := hr
    have hd : Matrix.diagonal d = e i.val := by
      apply Matrix.diagonal_eq_diagonal_iff.mpr
      intro j
      by_cases hji : j=i.val
      · rw [if_pos hji]
        exact mul_left_cancel₀ (hji.symm ▸ i.property : d j ≠ 0)
          ((hs j).trans (mul_one _).symm)
      rw [if_neg hji]
      exact by_contra fun h => hji (congrArg Subtype.val (hi ⟨j,h⟩))
    obtain ⟨V,hV⟩ := e_permute i.val
    exact ⟨U*V,by rw [he,hd,hV,ad_product]⟩
  rintro ⟨U,rfl⟩
  exact (projective_base _).conj U
end
end HeatKernel.FirstFoot.Triangle
