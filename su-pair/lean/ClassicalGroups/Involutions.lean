/-
Identification of the critical set on the full matrix group at every positive time.
-/
import ClassicalGroups.Corners

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

variable [FiniteDimensional ℂ E]

variable {T : Anti E} {P : group T} {X Y : Op E}

omit [FiniteDimensional ℂ E] in
theorem cis_real {s : ℝ} : conj (cis s) = cis s ↔ sin s = 0 := by
  have he : (cis s).im = sin s := Complex.exp_ofReal_mul_I_im _
  rw [← he,Complex.conj_eq_iff_im]

omit [FiniteDimensional ℂ E] in
theorem rotate_square {r e : ℕ} (b : Frame T r e) (θ : Coord r) :
    b.rotate θ * b.rotate θ = 1 ↔ ∀ i, sin (θ i) = 0 := by
  have h : b.rotate θ * b.rotate θ = 1 ↔ b.rotate (-θ) = b.rotate θ := by
    rw [Frame.rotate_neg,inv_eq_iff_mul_eq_one]
  rw [h]
  constructor
  · intro he i
    let j : Axis r e := .inl (.inl i)
    have hh := congrArg (fun U : group T => U.val (b.b j)) he
    simp only [Frame.rotate_apply,j,doubled,Sum.elim_inl,Pi.neg_apply,cis_neg] at hh
    exact cis_real.mp (smul_left_injective ℂ (b.b.orthonormal.ne_zero j) hh)
  intro h
  apply Subtype.ext
  apply motion_eq b.b
  intro j
  rw [Frame.rotate_apply,Frame.rotate_apply]
  rcases j with (i|i)|i <;> simp [doubled,cis_real.mpr (h _)]

theorem profile_stationary {M : Model E} {Q : M.El} (hq : Q * Q = 1)
    {f : Coord M.r → ℝ} (hf : Profile f) : Critical (M.value f) Q := by
  rw [critical_iff ((M.profile_regular hf).lower (by norm_num))]
  obtain ⟨m,F,hs,he⟩ := hf
  rw [← M.profile_value he]
  intro X h
  unfold Function.comp Model.summary
  rw [along_chain (u := fun i : Fin m => fun R => moment R (i.val+1))
    ((M.adjusted_smooth hs).differentiable (by norm_num))
    (fun i => (moment_reg _).lower (by norm_num))]
  simp only [first_zero hq h,mul_zero,sum_const_zero]

namespace Model

variable (M : Model E) {t : ℝ}

theorem stationary (ht : 0 < t) (Q : M.El) :
    Critical (M.heat t 1) Q ↔ Q * Q = 1 := by
  refine ⟨fun hc => ?_,fun hq => profile_stationary (M := M) hq (radial_profile _ ht)⟩
  obtain ⟨b,θ,_,rfl⟩ := turn_exists M.rank_pos (extra_le _) M.dim Q
  rw [rotate_square,← M.G.angular_critical ht]
  have he : M.heat t 1 ∘ b.rotate = M.G.angular t := funext (M.heat_axis ht b)
  rw [← he]
  exact rotate_critical b θ hc

end Model
end Polar
end
end HeatKernel.ClassicalGroups
