/-
Paired eigenspaces determine the conjugacy class of an involution in the connected group.
-/
import ClassicalGroups.Orientation

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

variable {T : Anti E} {P : group T} {X Y : Op E}

variable {r e : ℕ} {θ φ : Coord r}

theorem correct_orientation (hr : 0 < r) (b : Frame T r e)
    (hp : b.rotate θ * b.rotate θ = 1) {U : Motion E} (hu : Respects T U)
    (he : U * (b.rotate θ).val = P.val * U) : IsConj (b.rotate θ) P := by
  rw [isConj_iff]
  obtain ⟨A,hA⟩ := Packet.full hu
  by_cases hn : A.n = 0
  · have hd : determinant U = 1 := by rw [A.det hu hA,hn]; simp [countAxis]
    refine ⟨⟨U,hu,hd⟩,mul_inv_eq_iff_eq_mul.mpr ?_⟩
    exact Subtype.ext he
  have hd : determinant U = -1 := by rw [A.det hu hA]; simp [countAxis,hn]
  obtain ⟨V,hv,hD,hv'⟩ := exchange (T.fixed_sign A.n_real hn) b ⟨0,hr⟩ hp
  have hw : Respects T (U * V) := fun x => by rw [motion_mul,hv,hu,motion_mul]
  have hh : determinant (U*V) = 1 := by rw [det_mul,hd,hD]; norm_num
  refine ⟨⟨U*V,hw,hh⟩,mul_inv_eq_iff_eq_mul.mpr (Subtype.ext ?_)⟩
  change U * V * (b.rotate θ).val = P.val * (U * V)
  rw [mul_assoc,hv',← mul_assoc,he,mul_assoc]

theorem match_frames (hr : 0 < r) (b c : Frame T r e)
    (hp : b.rotate θ * b.rotate θ = 1) (σ : Equiv.Perm (Fin r))
    (hs : ∀ i, cis (θ i) = cis (φ (σ i))) : IsConj (b.rotate θ) (c.rotate φ) := by
  let τ := Equiv.sumCongr (Equiv.sumCongr σ σ) (Equiv.refl (Fin e))
  let U := b.b.equiv c.b τ
  have he (j : Axis r e) : U (b.b j) = c.b (τ j) := OrthonormalBasis.equiv_apply_basis ..
  have hrU : Respects T U := by
    apply respects_basis b.b
    rintro ((i|i)|i)
    · rw [b.mate,he,he]
      exact (c.mate (σ i)).symm
    · rw [← b.mate,T.square,map_smul,he,b.mate,he]
      change _ = T (c.b (.inl (.inr (σ i))))
      rw [← c.mate,T.square]
      rfl
    · rw [b.axis,he]
      exact (c.axis i).symm
  apply correct_orientation hr b hp hrU
  apply motion_eq b.b
  intro i
  rw [motion_mul,motion_mul,Frame.rotate_apply,map_smul,he,Frame.rotate_apply]
  rcases i with (i|i)|i <;> simp [τ,doubled,hs]
end Polar
end
end HeatKernel.ClassicalGroups
