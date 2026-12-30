/-
Gaussian expansion to arbitrary relative order with two derivatives on a moving plane.
-/
import PolarHeat.PlaneError
import PolarHeat.PullTwice
import PolarHeat.PointEquation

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

open Real

def pulse (d t : ℝ) (y : D) := t^(-d) * exp ((-1/t) * heatPhase y)

omit [FiniteDimensional ℝ D] in
lemma pulse_eq (d t : ℝ) (y : D) :
    pulse d t y = t^(-d) * exp (-(‖y‖^2)/(4*t)) := by
  rw [pulse,heatPhase,real_inner_self_eq_norm_sq]
  congr 2
  ring

/-- A genuine asymptotic expansion with fixed-direction spatial estimates
on a common neighborhood for each choice of directions. -/
structure PlaneExpansion (G : ℝ → D → ℝ) (b : ℕ) where
  d : ℝ
  mass : ℝ
  positive : 0 < mass
  A : ℝ → D → ℝ
  smooth : ContDiff ℝ ∞ (Function.uncurry A)
  one : A 0 0 = 1
  V : ℝ → D → ℝ
  error : JetError (pulse d) V b
  formula : ∀ᶠ y in 𝓝 (0:D), ∀ t, 0 < t → V t y = pulse d t y * A t y - G t y * mass
namespace Window
variable (w : Window E φ g U)
    [CompactSpace X] [MeasurableSpace X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    {μ : Measure X} {K : ℝ → X → X → ℝ} (k : HeatKernel E μ K)
    (c : Truncation χ) (hs : tsupport χ ⊆ U) (m : MovingPlane E φ i)
    {V : D → ℝ} {b j : ℕ}

include w k c hs m

variable [BorelSpace X] (q : ∀ t, 0 < t → ∀ x y, K t x y = K t y x)
include q

omit [FiniteDimensional ℝ D] in
theorem expansion (hd : halfDim T < b) :
    Nonempty (PlaneExpansion (fun t y => K t (φ 0) (φ (i y))) b) := by
  let n := b+3
  obtain ⟨R,C,h⟩ := w.trial c hs (n := n) (hd.trans_le (by unfold n; norm_cast; omega))
  obtain ⟨a,ha,h₀⟩ := h.initial k q
  let u := push φ U (cutoff g χ (n+1))
  let V (t : ℝ) (y : D) := u t (φ (i y)) - K t (φ (i y)) (φ 0) * a
  have hi : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,E) ∞ (φ ∘ i) :=
    w.smooth.comp (contMDiff_iff_contDiff.mpr i.contDiff)
  have hv (t : ℝ) (ht : 0 < t) : ContDiff ℝ 2 (V t) :=
    ((h.twice t ht).comp hi).sub
      ((((k.trial (φ 0)).twice t ht).comp hi).mul contDiff_const)
  have he (t : ℝ) (y : D) : leader t (i y) = pulse (halfDim T) t y := by
    rw [leader_eq,pulse_eq,i.norm_map]
  refine ⟨halfDim T,a,ha,(fun t y => approx g (n+1) t (i y)),?_,?_,V,?_,?_⟩
  · exact (w.normalized.approx_smooth (n+1)).comp
      (contDiff_fst.prodMk (i.contDiff.comp contDiff_snd))
  · simp [approx_zero,principal_origin]
  · have hh := w.jets k c hs m q (defect_form w.normalized c (n+1) U)
      (by unfold n;omega) hd hv
      (fun t y => Residual.exact_eval h.toTrial h₀ t (φ (i y)))
    simpa only [he] using hh
  have hh : Tendsto i (𝓝 0) (𝓝 0) := by simpa using i.continuous.tendsto 0
  filter_upwards [hh.eventually (w.domain.mem_nhds w.origin),hh.eventually c.near]
    with y hy hy' t ht
  unfold V u
  rw [w.value hy,cutoff,show χ (i y) = 1 from hy',one_mul,kernelSum,he,q t ht]
end Window
end
end PolarHeat.Riemann
