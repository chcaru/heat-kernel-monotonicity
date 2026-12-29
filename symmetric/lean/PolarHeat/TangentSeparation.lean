/-
A finite spectral subspace detects the full differential and provides a left inverse.
-/
import PolarHeat.FiniteSeparation

open MeasureTheory Filter InnerProductSpace
open scoped RealInnerProductSpace Topology

namespace PolarHeat.Representation
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]

open Module
open scoped InnerProductSpace

variable {T : H →L[ℝ] H} {V W : Submodule ℝ H}

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ] {b : X → H}

open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {z : E}

omit [CompleteSpace H] [FiniteDimensional ℝ E] in
lemma vanish_derivative {f : E → H} {D : E →L[ℝ] H} (hd : HasFDerivAt f D z)
    {w : H} (h : ∀ v, ⟪f v,w⟫ = 0) (u : E) : ⟪D u,w⟫ = 0 := by
  rw [real_inner_comm]
  have hh := (innerSL ℝ w).hasFDerivAt.comp z hd
  have he : (innerSL ℝ w) ∘ f = fun _ => 0 := by
    funext t
    exact (real_inner_comm (f t) w).trans (h t)
  rw [he] at hh
  exact DFunLike.congr_fun (hh.unique (hasFDerivAt_const _ _)) u

theorem separates_deriv (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hb : Continuous b) {c : E → X} {D : E →L[ℝ] H} (hd : HasFDerivAt (b ∘ c) D z)
    (hi : Function.Injective D) :
    ∃ V, Stable (moment μ b) V ∧ ∀ u : E, D u ∈ Vᗮ → u = 0 := by
  have h1 (u : E) (hu : u ∈ sphere 0 1) : ∃ V, Stable (moment μ b) V ∧ D u ∉ Vᗮ := by
    have hn : u ≠ 0 := by rintro rfl; simp at hu
    apply separates hb (fun h => hn (hi (h.trans (map_zero D).symm)))
    exact fun w hw => vanish_derivative hd (w := w) (fun t => hw (c t)) u
  obtain ⟨V,hV,h⟩ := finite_separation (isCompact_sphere 0 1) D.continuous h1
  refine ⟨V,hV,fun u hu => ?_⟩
  by_contra hn
  apply h (‖u‖⁻¹ • u)
  · rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,abs_inv,
      abs_norm,inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
  rw [map_smul]
  exact (Vᗮ).smul_mem _ hu

omit [CompleteSpace H] [FiniteDimensional ℝ E] in
lemma factor_inverse (hV : FiniteDimensional ℝ V) {D : E →L[ℝ] H}
    (hi : ∀ u, D u ∈ Vᗮ → u = 0) :
    ∃ L : H →L[ℝ] E, (∀ u, L (D u) = u) ∧ ∀ v ∈ Vᗮ, L v = 0 := by
  let P := V.orthogonalProjectionOnto
  have he {v : H} : P v = 0 ↔ v ∈ Vᗮ := by
    rw [← V.starProjection_apply_eq_zero_iff,V.starProjection_apply]
    exact Submodule.coe_eq_zero.symm
  let A := P.comp D
  have hk : A.toLinearMap.ker = ⊥ := by
    rw [eq_bot_iff]
    exact fun u hu => hi u (he.mp hu)
  obtain ⟨L,hL⟩ := LinearMap.exists_leftInverse_of_injective _ hk
  refine ⟨L.toContinuousLinearMap.comp P,fun u => DFunLike.congr_fun hL u,?_⟩
  intro v hv
  rw [ContinuousLinearMap.comp_apply,he.mpr hv,map_zero]

end
end PolarHeat.Representation
