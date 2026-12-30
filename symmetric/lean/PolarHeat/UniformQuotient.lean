/-
Uniform differentiation along an isometry family for a force vanishing at time zero.
-/
import PolarHeat.HeatContinuity

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {u v f g : ℝ → X → ℝ} {t : ℝ}

variable [CompactSpace X] [MeasurableSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    {s b : ℝ} {x : X} {ε : ℝ}

variable {A B : ℝ → X → ℝ}

variable {z w : ℝ}

/-- Uniform disappearance as time decreases to zero. -/
def Fades (g : ℝ → X → ℝ) : Prop :=
  (∀ s : ℝ, 0 < s → ∀ y, ContinuousAt (Function.uncurry g) (s,y)) ∧
    ∀ ε > (0:ℝ), ∀ᶠ s in 𝓝[>] (0:ℝ), ∀ y, |g s y| ≤ ε

variable {e : ℝ → X ≃ᵢ X}

omit [MeasurableSpace X] in
theorem Fades.uniform (hg : Fades g)
    (hc : Continuous (fun z : ℝ × X => e z.1 z.2)) (h₀ : ∀ y, e 0 y = y)
    (t : ℝ) (he : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Ioo 0 t, ∀ y,
      |g s (e a y) - g s y| ≤ ε := by
  obtain ⟨δ,hδ,hu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hg.2 _ (half_pos he))
  let S := Set.Icc (0:ℝ) 1 ×ˢ (Set.Icc δ t ×ˢ (Set.univ : Set X))
  have hS : IsCompact S := isCompact_Icc.prod (isCompact_Icc.prod isCompact_univ)
  let H (z : ℝ × ℝ × X) := g z.2.1 (e z.1 z.2.2)
  have hh : ContinuousOn H S := by
    intro z hz
    have h₁ := hg.1 z.2.1 (hδ.trans_le hz.2.1.1) (e z.1 z.2.2)
    exact (h₁.comp (f := fun p : ℝ × ℝ × X => (p.2.1,e p.1 p.2.2))
      (((continuous_fst.comp continuous_snd).prodMk
        (hc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))).continuousAt)).continuousWithinAt
  obtain ⟨r,hr,hd⟩ := Metric.uniformContinuousOn_iff.mp
    (hS.uniformContinuousOn_of_continuous hh) _ he
  filter_upwards [Ioo_mem_nhdsGT (lt_min hr one_pos)] with a ha s hs y
  rcases lt_or_ge s δ with h|h
  · exact (abs_sub _ _).trans ((add_le_add (hu ⟨hs.1,h⟩ _) (hu ⟨hs.1,h⟩ _)).trans_eq (add_halves ε))
  have hm : (s,y) ∈ Set.Icc δ t ×ˢ (Set.univ : Set X) := ⟨⟨h,hs.2.le⟩,Set.mem_univ _⟩
  have h₂ := hd (a,s,y) ⟨⟨ha.1.le,(lt_min_iff.mp ha.2).2.le⟩,hm⟩ (0,s,y)
    ⟨⟨le_rfl,zero_le_one⟩,hm⟩ (by
      simpa [Prod.dist_eq,Real.dist_eq,abs_of_pos ha.1,hr] using (lt_min_iff.mp ha.2).1)
  simpa [H,Real.dist_eq,h₀] using h₂.le

omit [MeasurableSpace X] in
theorem Fades.quotient (hg : Fades g)
    (hc : Continuous (fun z : ℝ × X => e z.1 z.2)) (h₀ : ∀ y, e 0 y = y)
    (hf : ∀ s : ℝ, 0 < s → ∀ y r, HasDerivAt (fun a => f s (e a y)) (g s (e r y)) r)
    (t : ℝ) (he : 0 < ε) :
    ∀ᶠ a in 𝓝[>] (0:ℝ), ∀ s ∈ Set.Ioo 0 t, ∀ y,
      |a⁻¹ * (f s (e a y) - f s y) - g s y| ≤ ε := by
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hg.uniform hc h₀ t he)
  filter_upwards [Ioo_mem_nhdsGT hδ] with a ha s hs y
  obtain ⟨r,hr,hh⟩ := exists_hasDerivAt_eq_slope (fun a => f s (e a y))
    (fun a => g s (e a y)) ha.1 (fun b _ => (hf s hs.1 y b).continuousAt.continuousWithinAt)
    (fun b _ => hf s hs.1 y b)
  rw [h₀,sub_zero,div_eq_inv_mul] at hh
  rw [← hh]
  exact hd ⟨hr.1,hr.2.trans ha.2⟩ s hs y
end
end PolarHeat.Riemann
