/-
Two spare time powers suffice per derivative of the extended Gaussian. At positive phase all orders are allowed.
-/
import PolarHeat.DampedBoundary

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open Real

namespace Damp

variable {H : E → ℝ} {a : ℝ} {q : ℝ × E}

theorem smooth (h : ContDiff ℝ ∞ H) (hp : ∀ y, 0 ≤ H y) (m : ℕ)
    (ha : 2 * (m:ℝ) < a ∨ 0 < H q.2) : ContDiffAt ℝ m (value H a) q := by
  have hq : ∀ᶠ v in 𝓝 q, 2 * (m:ℝ) < a ∨ 0 < H v.2 := by
    rcases ha with ha|ha
    · exact Eventually.of_forall fun _ => Or.inl ha
    exact ((h.continuous.continuousAt.comp continuousAt_snd).eventually
      (lt_mem_nhds ha)).mono fun _ hv => Or.inr hv
  clear ha
  induction m generalizing a with
  | zero =>
    rw [Nat.cast_zero,contDiffAt_zero]
    obtain ⟨S,hs,ho,hx⟩ := _root_.mem_nhds_iff.mp hq
    exact ⟨S,ho.mem_nhds hx,fun v hv => (continuous h hp
      (by simpa using hs hv)).continuousWithinAt⟩
  | succ m ih =>
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    refine ⟨gradient H a,?_,?_⟩
    · obtain ⟨S,hs,ho,hx⟩ := _root_.mem_nhds_iff.mp hq
      refine ⟨S,ho.mem_nhds hx,fun v hv => first h hp ?_⟩
      exact (hs hv).imp_left (by push_cast;intro h₁;linarith [(Nat.cast_nonneg (α := ℝ) m)])
    have hu := ih (a := a-1) (hq.mono fun _ h₁ => h₁.imp_left (by push_cast;intro;linarith))
    have hv := ih (a := a-2) (hq.mono fun _ h₁ => h₁.imp_left (by push_cast;intro;linarith))
    have hd := (h.fderiv_right (m := ∞) (by simp)).of_le (show (m:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
    have hg := h.of_le (show (m:ℕ∞ω) ≤ ∞ from WithTop.coe_le_coe.mpr le_top)
    exact (((contDiffAt_const.mul hu).add
      ((hg.contDiffAt.comp q contDiffAt_snd).mul hv)).smul contDiffAt_const).sub
      (hu.smul ((hd.contDiffAt.comp q contDiffAt_snd).clm_comp contDiffAt_const))
end Damp
end
end PolarHeat.Geometry
