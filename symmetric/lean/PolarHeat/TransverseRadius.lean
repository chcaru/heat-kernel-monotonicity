/-
Choose a second meridian for the continuity argument at aligned radii.
-/
import PolarHeat.SphericalCosine

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Real Submodule
variable {D : Submodule ℝ T} {r : ℝ}

open Module

theorem transverse_radius [FiniteDimensional ℝ T] (hd : 2 ≤ finrank ℝ D)
    (hr : 0 < r) (hv : v ∈ D) (hn : ‖v‖ = r) :
    ∃ w ∈ D, ‖w‖ = r ∧ ⟪v,w⟫ = 0 := by
  let x : D := ⟨v,hv⟩
  have hx : x ≠ 0 := norm_ne_zero_iff.mp (by rw [show ‖x‖ = r from hn]; exact hr.ne')
  have he := (ℝ ∙ x).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hx] at he
  obtain ⟨u,hu,hn'⟩ := exists_mem_ne_zero_of_ne_bot
    (show (ℝ ∙ x)ᗮ ≠ ⊥ from by intro h; rw [h,finrank_bot] at he;omega)
  have hp := norm_pos_iff.mpr hn'
  refine ⟨_,D.smul_mem (r / ‖u‖) u.property,?_,?_⟩
  · rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ r / ‖u‖)]
    exact div_mul_cancel₀ _ hp.ne'
  rw [real_inner_smul_right,show ⟪v,(u:T)⟫ = 0 from hu x (mem_span_singleton_self x),mul_zero]

theorem skew_radius [FiniteDimensional ℝ T] (hd : 2 ≤ finrank ℝ D)
    (hr : 0 < r) (hv : v ∈ D) (hn : ‖v‖ = r)
    {b : T} (hb : ‖b‖ = r) (he : |⟪v,b⟫| = r^2) :
    ∃ w ∈ D, ‖w‖ = r ∧ ⟪v,w⟫ = 0 ∧ ⟪w,b⟫ = 0 := by
  obtain ⟨w,hw,hp,hi⟩ := transverse_radius hd hr hv hn
  refine ⟨w,hw,hp,hi,?_⟩
  have hs := inner_eq_zero_symm.mp hi
  rcases (abs_eq (sq_nonneg r)).mp he with ht|ht
  · have h₁ : v - b = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
      (by rw [norm_sub_sq_real,hn,hb,ht]; ring))
    rwa [← sub_eq_zero.mp h₁]
  have h₁ : v + b = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp
    (by rw [norm_add_sq_real,hn,hb,ht];ring))
  rw [eq_neg_of_add_eq_zero_left (add_comm b v ▸ h₁ : b+v = 0),inner_neg_right,hs,neg_zero]

end SymmetricPair
end
end PolarHeat
