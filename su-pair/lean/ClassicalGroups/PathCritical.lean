/-
Constancy of the critical classes, critical order, nullspaces and indices along the full trace-to-kernel homotopy.
-/
import ClassicalGroups.Path

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

variable {t s : ℝ} {P Q : M.El}

theorem path_critical (ht : 0 < t) (hs : s ∈ Set.Icc (0:ℝ) 1) (P : M.El) :
    Critical (M.deform t s) P ↔ P * P = 1 := by
  rw [M.path_eq]
  have hf := M.blend_profile ht s
  refine ⟨fun hc => ?_,fun hp => profile_stationary (M := M) hp hf⟩
  obtain ⟨b,θ,_,rfl⟩ := turn_exists M.rank_pos (extra_le _) M.dim P
  rw [rotate_square]
  have he : M.value (M.blend t s) ∘ b.rotate = M.blend t s ∘ coords :=
    funext (M.profile_turn hf b)
  intro i
  have h := rotate_critical b θ hc i
  have ha := M.blend_dir ht (coords_mem θ).1 hs i
  rw [he,dir_coords (M.blend_smooth ht _)] at h
  simpa [ha.ne'] using h

theorem path_normal (ht : 0 < t) (hs : s ∈ Set.Icc (0:ℝ) 1) (hp : P * P = 1) :
    Normal (M.deform t s) P := by
  rw [M.path_eq]
  exact M.normal hp (M.blend_profile ht s) (M.blend_dir ht (coords_mem _).1 hs)

theorem path_order (ht : 0 < t) (hs : s ∈ Set.Icc (0:ℝ) 1)
    (hp : P * P = 1) (hq : Q * Q = 1) :
    M.deform t s P < M.deform t s Q ↔ M.multi P < M.multi Q := by
  have h (P Q : M.El) (hp : P * P = 1) (hq : Q * Q = 1) (he : M.multi P < M.multi Q) :
      M.deform t s P < M.deform t s Q := by
    have hh := (M.order ht hp hq).mpr he
    have hr : (M.multi P:ℝ) < M.multi Q := by exact_mod_cast he
    rw [deform,deform,M.defining_trace,M.defining_trace,M.count_pos hp,M.count_pos hq]
    rcases hs.1.eq_or_lt with hz|hz
    · rw [← hz]; linarith
    exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hs.2))
      (mul_lt_mul_of_pos_left hh hz)
  refine ⟨fun he => ?_,h _ _ hp hq⟩
  rcases lt_trichotomy (M.multi P) (M.multi Q) with a|a|a
  · exact a
  · have e := (M.orbit ht hp hq).mpr ((M.conj_iff hp hq).mpr a)
    rw [deform,deform,M.defining_trace,M.defining_trace,M.count_pos hp,M.count_pos hq,
      a,e] at he
    exact False.elim (lt_irrefl _ he)
  exact False.elim (he.not_ge (h _ _ hq hp a).le)

theorem path_index (ht : 0 < t) (hs : s ∈ Set.Icc (0:ℝ) 1) (hp : P * P = 1) :
    IsGreatest (NegativeDims (M.deform t s) P) (M.blockDim (M.multi P) M.G.extra) ∧
    ∀ X, Radical (M.deform t s) P X ↔ TangentTo {Q | IsConj P Q} P X := by
  have h := M.path_normal ht hs hp
  rw [← M.plus_dim hp]
  exact ⟨h.index hp,fun _ => h.orbit hp⟩
end Model

end Polar
end
end HeatKernel.ClassicalGroups
