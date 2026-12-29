/-
Obtain polar analysis from Laplace data, a local log parametrix and the heat equation in orbit coordinates.
-/
import PolarHeat.SplitDivergence
import PolarHeat.PoleExtension
import PolarHeat.DiagonalGerm
import PolarHeat.FactorAnalysis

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

open Harmonic ContDiff

/-- At a regular point extend the angular coordinates by isotropy elements.
Only a germ of these coordinates is used. Density is scaled by a constant
so its restriction to the central slice is the absolute sine product. -/
structure OrbitPatch (T : Transvection M) (R : ι → Factor V) where
  dim : ℕ
  swing : EuclideanSpace ℝ (Fin dim) → X ≃ᵢ X
  fixed : ∀ z, swing z T.pole = T.pole
  atZero : swing 0 = IsometryEquiv.refl X
  density : V → EuclideanSpace ℝ (Fin dim) → ℝ
  metric : V → EuclideanSpace ℝ (Fin dim) →
    EuclideanSpace ℝ (Fin dim) →ₗ[ℝ] EuclideanSpace ℝ (Fin dim)
  slice : ∃ n, Natural R n ∧ ∀ y, density y 0 = jac R n y

/-- The ordinary heat equation in both coordinate blocks, for every source. -/
def CoordinateHeat (T : Transvection M) (R : ι → Factor V) (K : ℝ → X → X → ℝ) :=
  ∀ x, Free R x → ∃ p : OrbitPatch T R, ∀ a t, 0 < t →
    HasDerivAt (fun s => K s a (T.chart x))
      (blockLaplacian p.density p.metric
        (fun y z => K t a (p.swing z (T.chart y))) x 0) t

omit [MeasurableSpace X] [BorelSpace X] in
lemma CoordinateHeat.radial (h : CoordinateHeat T R K) (k : Canonical K)
    (ht : 0 < t) (hf : ContDiff ℝ ∞ (onFlat T K t)) (hx : Free R x) :
    HasDerivAt (fun s => onFlat T K s x) (radialOp R (onFlat T K t) x) t := by
  obtain ⟨p,hp⟩ := h x hx
  obtain ⟨n,hn,hρ⟩ := p.slice
  have he : (fun y z => K t T.pole (p.swing z (T.chart y))) =
      (fun y _ => onFlat T K t y) := by
    funext y z
    simpa only [p.fixed,onFlat] using k.invariant (p.swing z) t ht T.pole (T.chart y)
  have hh := hp T.pole t ht
  rw [he,radial_trace hn hf hx _ _ hρ] at hh
  exact hh

/-- No pole, wall, cut or radial differential estimate is assumed here. -/
theorem polar_analysis (g : MetricRoots X R L) (q : CentralForm R L) (p : LaplaceData μ K)
    (e : DiagonalExtension (onFlat g.T K)) (h : CoordinateHeat g.T R K) :
    PolarAnalysis g := by
  have sp := p.spectrum g.D
  have hk := p.canonical g.T.S g.M.joining
  have hf (s : ℝ) (hs : 0 < s) : ContDiff ℝ ∞ (onFlat g.T K s) := by
    obtain ⟨A,ha⟩ := sp.expansion
    rw [ha s hs]
    exact A.spectrum.spatial hs
  have hd (s : ℝ) (hs : 0 < s) := (hf s hs).differentiable (by simp)
  have hp (s : ℝ) (hs : 0 < s) (y : V) : 0 < onFlat g.T K s y := p.kernel.pos s hs _ _
  obtain ⟨b,D,B,r,est⟩ := p.estimates
  exact ⟨inferInstance,inferInstance,μ,inferInstance,K,⟨p⟩,q.toSimple,pole_germ g.T p.kernel est,hp,e.near hp hd,
    fun _ => off_pole sp p.kernel est,fun _ ht i y => g.wall hk q i ht (hd _ ht y),
    fun _ ht _ => h.radial hk ht (hf _ ht)⟩
end
end PolarHeat
