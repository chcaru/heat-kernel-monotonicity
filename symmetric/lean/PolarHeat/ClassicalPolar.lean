/-
Derive the polar heat equation, its pole estimates and the wall condition for classical kernels.
-/
import PolarHeat.ClassicalWalk
import PolarHeat.PolarLaplacian
import PolarHeat.CoordinateHeat

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (x : X) (v : TangentSpace 𝓘(ℝ,E) x)

variable {F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x)}
    [FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x)]
    (hf : (R.pair h x).Flat F) [Fintype ((R.pair h x).Root F)]

open Geometry

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} (s : Symmetric E X) (k : HeatKernel E μ K)
include s k

open PDE

theorem radial_heat {t : ℝ} (ht : 0 < t)
    (u : F) (hu : Free ((R.pair h x).roots hf) u) :
    HasDerivAt (fun r => onFlat (R.metricRoots h x hf).T K r u)
      (radialOp ((R.pair h x).roots hf) (onFlat (R.metricRoots h x hf).T K t) u) t := by
  haveI : Nonempty X := ⟨x⟩
  let f (y : X) := K t y x
  have hi (e : X ≃ᵢ X) (he : e x = x) (y : X) : f (e y) = f y := by
    have hh := (k.invariant E e k).2 t ht y x
    rw [he] at hh
    exact hh.symm
  have H := s.fundamental k
  have h₁ : Twice E f := (k.trial x).twice t ht
  have he : onFlat (R.metricRoots h x hf).T K t = f ∘ (R.orbit h x).chart F :=
    funext (fun y => H.2.1 t ht x (R.Exp h x y))
  rw [he,← R.radial_laplacian h x hf h₁ hi u hu]
  have h₂ := (k.trial x).equation t ht (R.Exp h x u)
  rw [Pi.zero_apply,Pi.zero_apply,add_zero] at h₂
  apply h₂.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with r hr using H.2.1 r hr x (R.Exp h x u)

theorem polar_data :
    PolarData ((R.pair h x).periods hf) ((R.pair h x).roots hf)
      (onFlat (R.metricRoots h x hf).T K) := by
  let g := R.metricRoots h x hf
  haveI := k.volume.1
  obtain ⟨p⟩ := s.resolved k
  have q := R.central h x hf
  have sp := p.spectrum g.D
  have hk := s.canonical k
  have hd (a : ℝ) (ha : 0 < a) : Differentiable ℝ (onFlat g.T K a) := by
    obtain ⟨A,he⟩ := sp.expansion
    rw [he a ha]
    exact (A.spectrum.spatial ha).differentiable (by simp)
  have hp (a : ℝ) (ha : 0 < a) (y : F) : 0 < onFlat g.T K a y := p.kernel.pos a ha _ _
  obtain ⟨b,D,B,r,est⟩ := p.estimates
  obtain ⟨e⟩ := R.logControl h x hf s k
  exact ⟨q.toSimple,pole_germ g.T p.kernel est,hp,⟨e.r,e.radius,e.near hd hp⟩,
    fun _ => off_pole sp p.kernel est,fun _ ht i y => g.wall hk q i ht (hd _ ht y),
    fun _ ht => R.radial_heat h x hf s k ht⟩
end Reflections

end
end PolarHeat.Riemann
