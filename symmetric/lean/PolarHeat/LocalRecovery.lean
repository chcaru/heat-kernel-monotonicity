/-
Finite invariant observations give a smooth local inverse throughout a neighborhood.
-/
import PolarHeat.TangentSeparation
import PolarHeat.SmoothInverse
import PolarHeat.IntrinsicVolume

open MeasureTheory Filter InnerProductSpace
open scoped RealInnerProductSpace Topology

namespace PolarHeat.Representation
noncomputable section

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H]

open Module
open scoped InnerProductSpace

variable {T : H →L[ℝ] H} {V W : Submodule ℝ H}

variable {X : Type} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [CompactSpace X] {μ : Measure X} [IsFiniteMeasure μ] {b : X → H}

open Metric
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {z : E}

open Manifold Geometry
open scoped Manifold ContDiff
variable [ChartedSpace E X] [IsManifold 𝓘(ℝ,E) ∞ X]

def Recover (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (b : X → H) (V : Submodule ℝ H) (x : X) : Prop :=
  ∃ g : H → X, ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,E) ∞ g (b x) ∧
    (∀ u v, u - v ∈ Vᗮ → g u = g v) ∧ ∀ᶠ y in 𝓝 x, g (b y) = y

def Captures (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [ChartedSpace E X]
    (b : X → H) (V : Submodule ℝ H) (p : X × X) : Prop :=
  b p.1 - b p.2 ∈ Vᗮ → p.1 = p.2 ∧ Recover E b V p.1

omit [CompleteSpace H] [MeasurableSpace X] [BorelSpace X] [CompactSpace X]
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X] in
lemma Captures.mono {p : X × X} (h : Captures E b V p) (hl : V ≤ W) :
    Captures E b W p := by
  intro h'
  obtain ⟨h1,g,hg,he,hu⟩ := h (Submodule.orthogonal_le hl h')
  exact ⟨h1,g,hg,fun u v h => he u v (Submodule.orthogonal_le hl h),hu⟩

set_option maxHeartbeats 600000 in
theorem local_capture (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure] (x : X)
    (hb : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,H) ∞ b)
    (hi : Function.Injective (fderiv ℝ (b ∘ (chartAt E x).symm) (chartAt E x x))) :
    ∃ V, Stable (moment μ b) V ∧ ∀ᶠ p in 𝓝 (x,x), Captures E b V p := by
  let e := chartAt E x
  let a := e x
  let f := b ∘ e.symm
  let D := fderiv ℝ f a
  have hx := mem_chart_source E x
  have hf : ∀ᶠ v in 𝓝 a, ContDiffAt ℝ ∞ f v := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hx)] with z hz
    exact contMDiffAt_iff_contDiffAt.mp ((hb _).comp z
      (contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds hz)))
  have hD := (hf.self_of_nhds.differentiableAt (by simp)).hasFDerivAt
  obtain ⟨V,hV,hsep⟩ := separates_deriv μ hb.continuous hD hi
  obtain ⟨L,hL,hnull⟩ := factor_inverse hV.finite hsep
  have hlin : HasFDerivAt (L ∘ f)
      ((ContinuousLinearEquiv.refl ℝ E) : E →L[ℝ] E) a := by
    convert L.hasFDerivAt.comp a hD using 1
    ext v
    exact (hL v).symm
  obtain ⟨g,hg⟩ := inverse_exists
    (hf.mono fun y hy => L.contDiff.contDiffAt.comp y hy) hlin
  let R := e.symm ∘ g ∘ L
  have he : ∀ᶠ y in 𝓝 x, g (L (b y)) = e y ∧ R (b y) = y := by
    filter_upwards [(e.continuousAt hx).eventually hg.left,e.open_source.mem_nhds hx] with y hy h
    change g (L (b (e.symm (e y)))) = e y at hy
    rw [e.left_inv h] at hy
    exact ⟨hy,by simp only [R,Function.comp_apply,hy,e.left_inv h]⟩
  have hreg := hg.regular
  change ∀ᶠ z in 𝓝 (L (b (e.symm (e x)))), ContDiffAt ℝ ∞ g z at hreg
  rw [e.left_inv hx] at hreg
  have ht : ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ,H) 𝓘(ℝ,E) ∞ R (b y) := by
    filter_upwards [((L.continuous.comp hb.continuous).tendsto x).eventually hreg,he,
      e.open_source.mem_nhds hx] with y hy hh hs
    have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm (g (L (b y))) := by
      rw [hh.1]
      exact contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hs))
    exact hc.comp (f := g ∘ L) _ (contMDiffAt_iff_contDiffAt.mpr
      (hy.comp (b y) L.contDiff.contDiffAt))
  have hv (u v : H) (h : u-v ∈ Vᗮ) : R u = R v := by
    have hi' := hnull _ h
    rw [map_sub,sub_eq_zero] at hi'
    simp only [R,Function.comp_apply,hi']
  refine ⟨V,hV,?_⟩
  filter_upwards [prod_mem_nhds (ht.and he.eventually_nhds) he] with p hp
  intro h
  have hu := hp.1.2
  exact ⟨hu.self_of_nhds.2.symm.trans ((hv _ _ h).trans hp.2.2),R,hp.1.1,hv,
    hu.mono fun _ h => h.2⟩

end
end PolarHeat.Representation
