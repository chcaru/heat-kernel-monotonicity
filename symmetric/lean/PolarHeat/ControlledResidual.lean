/-
Use the same positive trial for residuals of different differential orders.
-/
import PolarHeat.ResidualBound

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

open Real

/-- A pointwise bound by a small multiple of a common positive trial
plus an exponentially small remainder. -/
def Controlled (f u : ℝ → X → ℝ) (b : ℕ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x,
    2 * |f t x| ≤ t^b * u t x + exp (-R/(4*t))

variable {N : ℕ}

omit [MetricSpace X] [CompactSpace X] [MeasurableSpace X] in
lemma Controlled.add (a : Controlled f u N) (d : Controlled g u N) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x,
      |f t x| + |g t x| ≤ t^N * u t x + exp (-R/(4*t)) := by
  obtain ⟨P,hP,hp⟩ := a
  obtain ⟨Q,hQ,hq⟩ := d
  refine ⟨min P Q,lt_min hP hQ,?_⟩
  filter_upwards [hp,hq,self_mem_nhdsWithin] with t hf hg ht x
  change 0 < t at ht
  have hm (p : ℝ) (h : min P Q ≤ p) :
      exp (-p/(4*t)) ≤ exp (-min P Q/(4*t)) :=
    exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg h) (by positivity))
  linarith [hf x,hg x,hm P (min_le_left _ _),hm Q (min_le_right _ _)]

theorem Residual.control (k : HeatKernel E μ K) (h : Trial E u g)
    (d : Initial μ K u A) (p : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x, 0 ≤ u t x)
    (a : Controlled f u N) (b : Controlled g u N)
    (c : ∀ s, 0 < s → Continuous (f s)) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x z,
      Residual E μ K t x f z → |z| ≤ t^(N+1) * u t x + t * exp (-R/(4*t)) := by
  obtain ⟨R,hR,he⟩ := a.add b
  obtain ⟨δ,hδ,hd⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (p.and he)
  refine ⟨R,hR,?_⟩
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ one_pos)] with t ht x z hz
  have hh (s : ℝ) (hs : s ∈ Set.Ioo 0 t) := hd
    (show s ∈ Set.Ioo (0:ℝ) δ from ⟨hs.1,hs.2.trans (lt_min_iff.mp ht.2).1⟩)
  refine hz.power (fun s hs => c s hs.1) h d k ht.1 (lt_min_iff.mp ht.2).2.le N
    (fun _ hs => (hh _ hs).1) ?_
  intro s hs
  have he : exp (-R/(4*s)) ≤ exp (-R/(4*t)) := by
    rw [exp_le_exp,neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left hR.le (by have := hs.1; positivity)
      (by linarith [hs.2])
  exact action_abs_plus k (c s hs.1) (h.force hs.1) (fun y =>
    ((hh s hs).2 y).trans (add_le_add le_rfl he)) (h.time hs.1) hs.2.le x
end
end PolarHeat.Riemann
