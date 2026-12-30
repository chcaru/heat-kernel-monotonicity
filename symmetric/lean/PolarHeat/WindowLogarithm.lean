/-
Smooth Euclidean formula for the inverse of a moving exponential chart on a uniform neighborhood.
-/
import PolarHeat.NormalWindows

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [IsManifold 𝓘(ℝ,E) ∞ X] {f u : X → ℝ} {p x : X} {z : E}
open Geometry

variable [FiniteDimensional ℝ E]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval
open Shot Metric
variable {U : E × E → C(I,E × E)} {L : E × E → E × E} {A : E → E →L[ℝ] E}
    {P : E × E → E} {G : E → E → Form E} {F : E → E → X}

namespace LocalShot

variable (h : LocalShot E x P L)

omit [IsRiemannianManifold 𝓘(ℝ,E) X] [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E
    (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (hs : ∀ p, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (F p))
    (he : ∀ᶠ q in 𝓝 (chartAt E x x,(0:E)), G q.1 q.2 = pull (chartForm x) P q ∧
        F q.1 q.2 = (chartAt E x).symm (P q))
include h he

omit [IsManifold 𝓘(ℝ,E) ∞ X] in
theorem logarithm {r : ℝ} (hr : 0 < r) :
    ∃ Z : E × E → E, ContDiff ℝ ∞ Z ∧
      ∀ᶠ q in 𝓝 (chartAt E x x,x), Z (q.1,chartAt E x q.2) ∈ ball 0 r ∧
        F q.1 (Z (q.1,chartAt E x q.2)) = q.2 ∧ q.2 ∈ (chartAt E x).source := by
  let a := chartAt E x x
  have ha : paired P (a,0) = (a,a) := Prod.ext rfl h.base.self_of_nhds.1
  have hd := h.inv.regular
  have hz := h.inv.left.self_of_nhds
  have hi := h.inv.right
  rw [ha] at hd hz hi
  obtain ⟨Z,hZ,hze⟩ := Geometry.extend (hd.mono fun _ hv => hv.snd)
  have ht := hd.self_of_nhds.continuousAt.tendsto
  rw [hz] at ht
  have hu : Tendsto (fun q : E × X => (q.1,chartAt E x q.2)) (𝓝 (a,x)) (𝓝 (a,a)) :=
    continuousAt_fst.tendsto.prodMk_nhds (((chartAt E x).continuousAt (mem_chart_source E x)).tendsto.comp
      continuousAt_snd.tendsto)
  refine ⟨Z,hZ,?_⟩
  filter_upwards [hu.eventually hi,hu.eventually hze,(ht.comp hu).eventually he,
    (continuousAt_snd.tendsto.comp (ht.comp hu)).eventually (ball_mem_nhds _ hr),continuousAt_snd.eventually
    ((chartAt E x).open_source.mem_nhds (mem_chart_source E x))] with q hq hZ' he' hb hx
  let u := L (q.1,chartAt E x q.2)
  have hu' : u.1 = q.1 := congrArg Prod.fst hq
  have hw : P u = chartAt E x q.2 := congrArg Prod.snd hq
  have hζ : Z (q.1,chartAt E x q.2) = u.2 := hZ'
  rw [hζ]
  refine ⟨hb,?_,hx⟩
  have hm : F u.1 u.2 = (chartAt E x).symm (P u) := he'.2
  rwa [hu',hw,(chartAt E x).left_inv hx] at hm
end LocalShot
end
end PolarHeat.Riemann
