/-
Gluing the regular and critical divisions with preservation of vanishing first jets.
-/
import ClassicalGroups.NormalDivision

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]

namespace Atlas

variable (D : Atlas E V) {q : E → V →L[ℝ] ℝ} {f : E → W}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W] in
theorem regular_division (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f)
    {x : E} (hc : q x ≠ 0) :
    ∃ L : E → (V →L[ℝ] ℝ) →L[ℝ] W, ∀ᶠ y in 𝓝 x,
      ContDiffAt ℝ ∞ L y ∧ (y ∈ D.K → D.Factor q f y (L y)) := by
  obtain ⟨v,hv⟩ : ∃ v, q x v ≠ 0 := by
    by_contra! h
    exact hc (ContinuousLinearMap.ext h)
  let e : (V →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have he : ContDiff ℝ ∞ (fun y => q y v) := hq.clm_apply contDiff_const
  refine ⟨fun y => e.smulRight ((q y v)⁻¹ • f y),?_⟩
  filter_upwards [he.continuous.continuousAt.eventually_ne hv] with y hy
  have ha : ContDiff ℝ ∞ (fun w : W => e.smulRight w) := by fun_prop
  refine ⟨ha.contDiffAt.comp y ((he.contDiffAt.inv hy).smul hf.contDiffAt),fun _ => ⟨?_,fun h => ?_⟩⟩
  · exact smul_inv_smul₀ hy (f y)
  · exact (hy (by simp [h])).elim

theorem divide (hq : ContDiff ℝ ∞ q) (hf : ContDiff ℝ ∞ f)
    (hz : ∀ x ∈ D.K, q x = 0 → f x = 0) (hn : D.Clean q) :
    ∃ L : E → (V →L[ℝ] ℝ) →L[ℝ] W, ContDiff ℝ ∞ L ∧
      ∀ x ∈ D.K, D.Factor q f x (L x) := by
  refine glue D.compact (D.Factor q f) ?_ ?_
  · intro x u hu v hv a b _ _ he
    change D.Factor q f x u at hu
    change D.Factor q f x v at hv
    refine ⟨?_,fun h h' => by rw [hu.2 h h',hv.2 h h']; simp⟩
    rw [_root_.add_apply,_root_.smul_apply,
      _root_.smul_apply,hu.1,hv.1,← add_smul,he,one_smul]
  · intro x hx
    by_cases hc : q x = 0
    · exact D.critical_division hq hf hz hn hx hc
    exact D.regular_division hq hf hc

end Atlas
end
end HeatKernel.ClassicalGroups.Matching
