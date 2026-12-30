/-
All time orders, with two spatial derivatives, at each regular unique minimizing endpoint.
-/
import PolarHeat.OffJets
import PolarHeat.PlaneExpansion

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {φ : T → X} {a : T} {x : X}

open Geometry Metric

variable {g : T → Form T} {U : Set T} {χ : T → ℝ}
    {f : ℝ → T → ℝ} {n : ℕ} {t : ℝ}

variable {D : Type} [NormedAddCommGroup D] [InnerProductSpace ℝ D]
    [FiniteDimensional ℝ D] {i : D →ₗᵢ[ℝ] T} {y : D}

/-- Off the cut, the order of the approximation and the leading dimension
are prescribed. The mass is fixed by normalization at the pole. -/
structure ExpansionAt (y : D) (G : ℝ → D → ℝ) (d : ℝ) (A : ℝ → D → ℝ) (b : ℕ) where
  mass : ℝ
  positive : 0 < mass
  diagonal : Tendsto (fun t => t^d * G t 0) (𝓝[>] (0:ℝ)) (𝓝 (1/mass))
  smooth : ContDiff ℝ ∞ (Function.uncurry A)
  V : ℝ → D → ℝ
  error : AtJets y (pulse d) V b
  formula : ∀ᶠ z in 𝓝 y, ∀ t, 0 < t → V t z = pulse d t z * A t z - G t z * mass

namespace Window
variable (w : Window E φ g U)
    [CompactSpace X] [MeasurableSpace X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    {μ : Measure X} {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)
    (c : Truncation χ) (hs : tsupport χ ⊆ U) (m : MovingPlane E φ i)
    {V : D → ℝ} {b j : ℕ}

include w k c hs m

variable [BorelSpace X] (M : Symmetric E X) {ρ : ℝ}
include M

open Reflections

omit [FiniteDimensional ℝ D] in
theorem off_expansion (ha : raySet (i y) ⊆ U)
    (hc : ∀ z ∈ raySet (i y), χ =ᶠ[𝓝 z] fun _ => 1)
    (hu : Unbroken φ (i y)) (hd : halfDim T < b) :
    Nonempty (ExpansionAt y (fun t z => K t (φ 0) (φ (i z))) (halfDim T)
      (fun t z => approx g (b+3+1) t (i z)) b) := by
  let n := b+3
  obtain ⟨r,hp,hg⟩ := w.detour c hs ha hc hu
  obtain ⟨R,C,h⟩ := w.trial c hs (n := n) (hd.trans_le (by unfold n; norm_cast; omega))
  obtain ⟨a,ha',h₀⟩ := h.initial k (M.fundamental k).2.1
  let u := push φ U (cutoff g χ (n+1))
  let V (t : ℝ) (z : D) := u t (φ (i z)) - K t (φ (i z)) (φ 0) * a
  have hi : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ (φ ∘ i) :=
    w.smooth.comp (contMDiff_iff_contDiff.mpr i.contDiff)
  have hv (t : ℝ) (ht : 0 < t) : ContDiff ℝ 2 (V t) :=
    ((h.twice t ht).comp hi).sub
      ((((k.trial (φ 0)).twice t ht).comp hi).mul contDiff_const)
  have he (t : ℝ) (z : D) : leader t (i z) = pulse (halfDim T) t z := by
    rw [leader_eq,pulse_eq,i.norm_map]
  refine ⟨a,ha',?_,?_,V,?_,?_⟩
  · simpa only [map_zero] using h.limit k h₀ ha'
  · exact (w.normalized.approx_smooth (n+1)).comp
      (contDiff_fst.prodMk (i.contDiff.comp contDiff_snd))
  · have hh := w.off_jets k c hs m M (ha (ray_mem _)) hg hp (defect_form w.normalized c (n+1) U)
      (defect_interior w.normalized c (n+1) U) (by unfold n;omega) hd hv
      (fun t z => Residual.exact_eval h.toTrial h₀ t (φ (i z)))
    simpa only [he] using hh
  have hh := i.continuous.tendsto y
  filter_upwards [hh.eventually (w.domain.mem_nhds (ha (ray_mem _))),
    hh.eventually (hc _ (ray_mem _))] with z hz hz' t ht
  unfold V u
  rw [w.value hz,cutoff,show χ (i z) = 1 from hz',one_mul,kernelSum,he,(M.fundamental k).2.1 t ht]
end Window
end
end PolarHeat.Riemann
