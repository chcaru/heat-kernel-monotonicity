/-
Extend an expansive linear step on the dual by Hahn–Banach. No surjectivity is needed.
-/
import Mathlib.Analysis.Normed.Module.HahnBanach

open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {U V : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem dual_step (B : U →ₗ[ℝ] V) (h : ∀ u, ‖u‖ ≤ ‖B u‖)
    (hi : Function.Injective B) (l : StrongDual ℝ U) :
    ∃ m : StrongDual ℝ V, ‖m‖ ≤ ‖l‖ ∧ ∀ u, m (B u) = l u := by
  let e := LinearEquiv.ofInjective B hi
  let f : B.range →ₗ[ℝ] ℝ := l.toLinearMap.comp e.symm.toLinearMap
  have hb (z : B.range) : ‖f z‖ ≤ ‖l‖ * ‖z‖ := by
    refine (l.le_opNorm (e.symm z)).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have h₁ : B (e.symm z) = z.val := congrArg Subtype.val (e.apply_symm_apply z)
    exact (h (e.symm z)).trans (le_of_eq (congrArg norm h₁))
  obtain ⟨m,hm,he⟩ := exists_extension_norm_eq B.range (f.mkContinuous ‖l‖ hb)
  refine ⟨m, he.le.trans (f.mkContinuous_norm_le (norm_nonneg l) hb),fun u => ?_⟩
  change m (e u).val = _
  rw [hm]
  change l (e.symm (e u)) = _
  rw [e.symm_apply_apply]

end
end PolarHeat.Riemann.Diffusion
