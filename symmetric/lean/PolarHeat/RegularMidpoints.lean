/-
A regular endpoint lifts inside a period cell. Recover the scalar and half-time laws needed for cut comparisons.
-/
import PolarHeat.SheetRegular

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE MeasureTheory Metric Module Deck

variable {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M} {x : V}

attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite


variable {K : ℝ → X → X → ℝ} [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [CompactSpace X] [FiniteDimensional ℝ V]
    {a : X} {D B r t : ℝ}

open Bridge
variable {σ : ℝ → ℝ}

omit [FiniteDimensional ℝ V] in
lemma InCell.internal (hx : InCell L x) (ht : t ∈ Set.Ioo (0:ℝ) 1) : Single L (t • x) := by
  have h := hx.smul (Set.Ioo_subset_Icc_self ht)
  refine ⟨0,h,?_⟩
  intro z hz
  by_contra he
  have hh := (h.nearest_iff hz.1).mp hz
  rw [real_inner_smul_left] at hh
  linarith [mul_le_mul_of_nonneg_left (cell_iff.mp hx _ hz.1) ht.1.le,
    mul_pos (sub_pos.mpr ht.2) (sq_pos_of_pos (norm_pos_iff.mpr he))]

omit [MeasurableSpace X] [BorelSpace X] [FiniteDimensional ℝ V] in
lemma RegularSheets.value (h : RegularSheets L R σ T K) (d : RadialMetric R T) (k : Canonical K)
    (ha : ExtendsPast T.pole a) :
    ∃ P : ℝ, Tendsto (fun t => scale σ (energy T.pole a) t * K t T.pole a) (𝓝[>] 0) (𝓝 P) := by
  obtain ⟨γ,hγ,hp,s,hs,rfl⟩ := ha
  obtain ⟨f,hf,v,hv,_,he⟩ := M.lift_segment hγ
  rw [hp] at hf
  rw [he s (Set.Ioo_subset_Icc_self hs)]
  have hx := hv.smul (Set.Ioo_subset_Icc_self hs)
  have hm := hv.internal hs
  have H := (h 0 (s • v) (by simpa) (by simpa)).value
  simp only [sub_zero,translated] at H
  unfold energy
  rw [(M.cell hf).mp hx]
  refine ⟨_,H.congr' ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact congrArg (_ * ·) (LaplaceData.profile d k ht _ _ hf _).symm

/-- Local bridge input. All endpoints in the half-time data are
interior to a minimizing geodesic. No derivative limit at a cut is used. -/
structure BridgeInput (T : Transvection M) (μ : Measure X) (K : ℝ → X → X → ℝ)
    (σ : ℝ → ℝ) : Prop where
  weight : ∀ t, 0 < t → 0 < σ t
  diff : ∀ x v w t, 0 < t → ∀ a, Differentiable ℝ
    (fun s => K t a (pathIn T.chart x v w s))
  joint : ∀ x v w t, 0 < t → Continuous
    (fun p : ℝ × X => deriv (fun s => K t p.2 (pathIn T.chart x v w s)) p.1)
  gradient : ∀ x v w, ∀ e : ℝ, 0 < e → ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ b,
    |4*t * velocity K (pathIn T.chart x v w) t b| ≤
      exp ((e - dist b (pathIn T.chart x v w 0) ^ 2) / (4*t))
  bounds : ∀ y, LocalBounds μ K σ T.pole y
  half : ∀ x v w, HalfDerivative K T.pole (pathIn T.chart x v w)

omit [FiniteDimensional ℝ V] in
lemma BridgeInput.estimates (b : BridgeInput T μ K σ) (p : LaplaceData μ K)
    (d : RadialMetric R T) (h : RegularSheets L R σ T K) :
    SheetEstimates M μ K σ T.pole T.chart := by
  obtain ⟨a,D,B,r,e⟩ := p.estimates
  refine ⟨T.mem,b.weight,?_,fun x v w => ⟨e.upper,b.gradient x v w⟩,b.bounds,b.half,
    fun _ => h.value d (p.canonical T.S M.joining)⟩
  intro x v w
  refine ⟨p.kernel.pos,?_,?_,b.diff x v w,b.joint x v w,?_⟩
  · exact fun t ht a => (p.kernel.joint t ht).comp (continuous_const.prodMk continuous_id)
  · exact fun t ht a => (p.kernel.joint t ht).comp (continuous_id.prodMk continuous_const)
  · intro t ht a y
    simpa only [add_halves] using p.kernel.law _ (half_pos ht) _ (half_pos ht) a y
end
end PolarHeat
