/-
The flat and the nonzero root spaces give an orthogonal resolution of the full tangent space.
-/
import PolarHeat.RestrictedWeights

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] (i : M.Root F)

include h

theorem disjoint {χ ψ : F × F → ℝ} (hne : χ ≠ ψ)
    (z : T) (hz : z ∈ M.joint ψ) : (M.joint χ).starProjection z = 0 :=
  ((M.joint χ).starProjection_apply_eq_zero_iff).mpr
    ((Submodule.mem_orthogonal _ _).mpr fun _ hw =>
      ((M.orthogonal h).isOrtho hne).inner_eq hw hz)

theorem split_induction {p : T → Prop} (flat : ∀ v ∈ F, p v)
    (root : ∀ j : M.Root F, ∀ v ∈ M.joint j.1, p v)
    (add : ∀ x y, p x → p y → p (x+y)) (x : T) : p x := by
  have hx : x ∈ ⨆ χ : F × F → ℝ, M.joint χ := by rw [M.resolves h];trivial
  refine Submodule.iSup_induction (motive := p) _ hx ?_ (flat 0 F.zero_mem) add
  intro χ v hv
  by_cases hn : χ = 0
  · rw [hn,M.joint_zero h] at hv
    exact flat v hv
  by_cases hz : M.joint χ = ⊥
  · rw [hz,Submodule.mem_bot] at hv
    exact hv.symm ▸ flat _ F.zero_mem
  exact root ⟨χ,hn,hz⟩ _ hv

variable [Fintype (M.Root F)]

theorem projections (x : T) :
    x = F.starProjection x + ∑ j : M.Root F, (M.joint j.1).starProjection x := by
  classical
  induction x using M.split_induction h with
  | flat v hv =>
    rw [starProjection_eq_self_iff.mpr hv]
    have hz (j : M.Root F) : (M.joint j.1).starProjection v = 0 :=
      M.disjoint h j.2.1 _ (by rw [M.joint_zero h]; exact hv)
    rw [Finset.sum_eq_zero (fun j _ => hz j),add_zero]
  | root j v hv =>
    have hz : F.starProjection v = 0 := by
      rw [← M.joint_zero h]
      exact M.disjoint h (Ne.symm j.2.1) _ hv
    rw [hz,zero_add,Finset.sum_eq_single j,starProjection_eq_self_iff.mpr hv]
    · exact fun k _ hk => M.disjoint h (fun he => hk (Subtype.ext he)) _ hv
    simp
  | add a b ha hb =>
    simp only [map_add,Finset.sum_add_distrib]
    exact (congrArg₂ (· + ·) ha hb).trans (add_add_add_comm ..)

omit h in
theorem inner_project (W : Submodule ℝ T) (x : T) :
    ⟪x,W.starProjection x⟫ = ‖W.starProjection x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,W.inner_starProjection_left_eq_right,
    starProjection_eq_self_iff.mpr (W.starProjection_apply_mem x)]

theorem parseval (x : T) :
    ‖x‖^2 = ‖F.starProjection x‖^2 +
      ∑ j : M.Root F, ‖(M.joint j.1).starProjection x‖^2 := by
  have he := congrArg (fun v => ⟪x,v⟫) (M.projections h x)
  simpa only [real_inner_self_eq_norm_sq,inner_add_right,inner_sum,inner_project] using he

end SymmetricPair
end
end PolarHeat
