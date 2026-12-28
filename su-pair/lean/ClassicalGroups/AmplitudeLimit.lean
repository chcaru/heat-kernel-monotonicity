/-
The root tends to zero and is a positive continuous-at-zero factor times the target displacement.
-/
import ClassicalGroups.SolveAmplitude

open Finset Real Filter
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator ContDiff

namespace HeatKernel.FirstFoot.Branches
noncomputable section

open Wronskians Turns Transitions

variable {n : ℕ} {s t r : ℝ} {i j k l : Fin n} {z w : E n}

namespace Model.Strip

variable {a : Bool} {f : Plane → ℝ} {M : Model f a} {δ : ℝ} (h : M.Strip δ)


theorem vanishes (h : M.Strip δ) : Tendsto (solve M δ) (𝓝 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have ht := half_pos M.hv
  have hh := Metric.tendsto_nhds.mp (target_cont a) (ε*(M.v 0 / 2)) (mul_pos hε ht)
  filter_upwards [h.solution,hh] with s hs he
  have hp := h.lower s _ hs.1 hs.2.1.le
  rw [Real.dist_eq,sub_zero,← hs.2.2,L,abs_mul,abs_of_pos (ht.trans_le hp)] at he
  rw [Real.dist_eq,sub_zero]
  exact lt_of_mul_lt_mul_right ((mul_le_mul_of_nonneg_left hp (abs_nonneg _)).trans_lt he) ht.le

def stretch (M : Model f a) (δ s : ℝ) := (M.v (s,solve M δ s))⁻¹

theorem stretch_limit (h : M.Strip δ) :
    Tendsto (stretch M δ) (𝓝 0) (𝓝 (M.v 0)⁻¹) :=
  (M.dv.continuousAt.tendsto.comp (tendsto_id.prodMk_nhds h.vanishes)).inv₀ M.hv.ne'

theorem solution_eq (h : M.Strip δ) : ∀ᶠ s : ℝ in 𝓝 0,
    solve M δ s = target a s * stretch M δ s ∧ 0 < stretch M δ s := by
  filter_upwards [h.solution] with s hs
  have hp := (half_pos M.hv).trans_le (h.lower s _ hs.1 hs.2.1.le)
  exact ⟨by rw [← hs.2.2,stretch,L,mul_inv_cancel_right₀ hp.ne'],inv_pos.mpr hp⟩

theorem roots (h : M.Strip δ) : ∀ᶠ s : ℝ in 𝓝 0,
    ∀ r : ℝ, |r| ≤ δ →
      ((oriented a r ∧ f (s,r) = 0) ↔ (active a s ∧ r = solve M δ s)) := by
  filter_upwards [h.solution] with s hs
  intro r hr
  have hh := h.good s r hs.1 hr
  rw [hh.2.2.2.2.1,L,shape_iff a _ _ _ hh.2.1]
  refine and_congr_right fun _ => ?_
  rw [← hs.2.2]
  exact ⟨fun he => (h.mono hs.1).injOn (abs_le.mp hr)
    (abs_le.mp hs.2.1.le) he,fun he => by rw [he];rfl⟩

end Model.Strip
end
end HeatKernel.FirstFoot.Branches
