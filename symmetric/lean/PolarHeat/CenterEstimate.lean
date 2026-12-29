/-
Convert a local jet on the regular patch into a test at the original singular point.
-/
import PolarHeat.FaceCenter

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

variable {P : Patch V X} {t u r ε τ a b A L : ℝ}

namespace Patch


lemma assembled [CompactSpace X] (hB : P.Bounds) (hr : P.Regular ε)
    (hs : ∀ᶠ t in 𝓝[>] (0:ℝ), Stein P.E P.coords (P.slice t (ε*t)) (ε*t) P.dim)
    (he : 0 < ε) (hu : ε < 1) {C₀ : ℝ} (hC : 0 ≤ C₀)
    (hD : 2*(P.dim+3) ≤ C₀) (hA : A+2 ≤ C₀) (h₀ : 0 ≤ A)
    (hc : ∀ x, |P.correction x| ≤ A)
    (hf : ∀ᶠ t in 𝓝[>] (0:ℝ), Flow (P.I t) (P.J t) (ε*t) C₀)
    {τ : ℝ → ℝ} (hτ : ∀ᶠ t in 𝓝[>] (0:ℝ), τ t ∈ Set.Icc t 1)
    (hj : ∀ᶠ z in P.center ε, |P.signal ε z-(L+τ z.1*a)-b*⟪P.y z.2,P.d⟫| ≤
      A*(ε*τ z.1 + ‖P.offset ε z.2‖^2)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), Estimates
      (collect P.E P.coords (P.slice t (ε*t)) (P.I t) (P.J t) ε)
      t ε (τ t) a b L C₀ := by
  obtain ⟨δ,hδ,hIn⟩ := hr.inner_bound hj
  have htime : Tendsto (fun t => C₀*(ε*t)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa using! ((shrink he).mono_right nhdsWithin_le_nhds).const_mul C₀
  filter_upwards [hs,hf,hτ,hIn,hB.outer hδ he hu a b L,self_mem_nhdsWithin,
    htime.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/6))] with t hst hft hτ' hi ho ht ht'
  have ht'' : 0 < t := ht
  have hp := mul_pos he ht''
  refine estimates_of_field hC P.dim_nonneg hA hD he hu ht'' (hτ'.1.trans hτ'.2) hτ'.1
    ht'.le (envelope h₀ hc ht'' he hu (ht''.trans_le hτ'.1) ?_) hst hft (if_neg hp.ne')
    (if_neg hp.ne') ?_
  · intro x
    rcases lt_or_ge ‖P.offset ε x‖ δ with hx|hx
    · exact .inl (hi x hx)
    exact .inr (ho _ (ht''.trans_le hτ'.1) hτ'.2 _ hx)
  intro x
  rw [P.shift,P.mass]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg (P.positive_gaussian hp x).le
    (P.cutoff _ (sub_pos.mpr (mul_lt_of_lt_one_left ht'' hu)) x))

lemma enlarge {I J : ℝ → ℝ} {C₀ : ℝ} (h : Flow I J u A)
    (hc : A ≤ C₀) (hp : ∀ v ∈ Set.Ioo 0 u,0 ≤ I v) :
    Flow I J u C₀ := by
  refine ⟨h.pos,h.ci,h.cj,?_⟩
  intro v hv
  obtain ⟨a,b,hd,he,h₁,h₂⟩ := h.rates v hv
  have ht := mul_le_mul_of_nonneg_right hc (add_nonneg (hp v hv) h.pos.le)
  exact ⟨a,b,hd,he,h₁.trans ht,h₂.trans ht⟩

end Patch
end
end PolarHeat.Face
