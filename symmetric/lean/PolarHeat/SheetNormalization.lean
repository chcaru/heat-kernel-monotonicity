/-
Remove the choice of scale from regular sheet estimates by matching the diagonal.
-/
import PolarHeat.DiagonalWeight
import PolarHeat.SheetRegular

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open PDE MeasureTheory Metric Module Bridge

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M}
    {a b x y : X} {r t s h : ℝ}


variable {K : ℝ → X → X → ℝ} {σ : ℝ → ℝ}

lemma RegularSheets.normalization (h : RegularSheets L R σ T K) :
    Tendsto (fun t => σ t * K t T.pole T.pole) (𝓝[>] 0) (𝓝 1) := by
  have h₀ : InCell L 0 := ⟨L.zero_mem,fun y _ => by rw [sub_zero,norm_zero]; exact norm_nonneg _⟩
  have h₁ : Single L 0 := by
    refine ⟨0,h₀,fun y hy => ?_⟩
    simpa using hy.2 0 L.zero_mem
  have hv := (h 0 0 (by simpa using h₀) (by simpa using h₁)).value
  simpa [translated,scale,amp,logAmp,logFactor,M.center _ _ T.mem] using hv

lemma RegularSheets.diagonal (h : RegularSheets L R σ T K)
    (hp : ∀ t, 0 < t → 0 < K t T.pole T.pole) :
    RegularSheets L R (diagWeight K T.pole) T K := by
  have ht := h.normalization
  have hn := ht.inv₀ one_ne_zero
  rw [inv_one] at hn
  have change_weight (d : ℝ) (f : ℝ → ℝ) (a : ℝ)
      (hl : Tendsto (fun t => scale σ d t * f t) (𝓝[>] 0) (𝓝 a)) :
      Tendsto (fun t => scale (diagWeight K T.pole) d t * f t) (𝓝[>] 0) (𝓝 a) := by
    have h' := hn.mul hl
    rw [one_mul] at h'
    refine h'.congr' ?_
    filter_upwards [self_mem_nhdsWithin,ht.eventually_ne one_ne_zero] with t ht' he
    have hs := left_ne_zero_of_mul he
    have hk := hp t ht'
    simp only [scale,diagWeight]
    field_simp
  intro c x hx hu
  have hc := h c x hx hu
  refine ⟨hc.smooth,change_weight _ _ _ hc.value,fun v => change_weight _ _ _ (hc.slope v),?_⟩
  intro v w
  obtain ⟨a,ha⟩ := hc.second_order v w
  exact ⟨a,change_weight _ _ _ ha⟩

end
end PolarHeat
