/-
The first argument of the reflection map has derivative twice the identity on the diagonal.
-/
import PolarHeat.IsometryParameters

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

namespace Reflections
variable (R : Reflections E X) (p : X)

variable [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [CompactSpace X]

def two (z : E × E) : E :=
  (chartAt E p) (R.s ((chartAt E p).symm z.1) ((chartAt E p).symm z.2))

theorem two_smooth : ContDiffAt ℝ ∞ (R.two p) (chartAt E p p,chartAt E p p) := by
  let e := chartAt E p
  let a := e p
  have hs := mem_chart_source E p
  have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm a :=
    contMDiffOn_chart_symm.contMDiffAt (e.open_target.mem_nhds (e.map_source hs))
  have h₁ : ContMDiffAt 𝓘(ℝ,E × E) 𝓘(ℝ,E) ∞ Prod.fst (a,a) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_fst
  have h₂ : ContMDiffAt 𝓘(ℝ,E × E) 𝓘(ℝ,E) ∞ Prod.snd (a,a) :=
    contMDiffAt_iff_contDiffAt.mpr contDiffAt_snd
  have h := ((Reflection.smooth R) _).comp (a,a)
    ((he.comp (a,a) h₁).prodMk (he.comp (a,a) h₂))
  have hi : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e (R.s (e.symm a) (e.symm a)) := by
    rw [(R.point _).1,e.left_inv hs]
    exact contMDiffOn_chart.contMDiffAt (e.open_source.mem_nhds hs)
  exact contMDiffAt_iff_contDiffAt.mp (hi.comp (f := fun z : E × E => R.s (e.symm z.1) (e.symm z.2)) (a,a) h)

theorem two_first (v : E) :
    fderiv ℝ (R.two p) (chartAt E p p,chartAt E p p) (v,0) = v + v := by
  let e := chartAt E p
  let a := e p
  let D := fderiv ℝ (R.two p) (a,a)
  have hd := ((R.two_smooth p).differentiableAt (by simp)).hasFDerivAt
  have hs := mem_chart_source E p
  have he : R.two p ∘ (fun z => (z,z)) =ᶠ[𝓝 a] id := by
    filter_upwards [e.open_target.mem_nhds (e.map_source hs)] with z hz
    change e (R.s (e.symm z) (e.symm z)) = z
    rw [(R.point _).1,e.right_inv hz]
  have hi := (hd.comp (f := fun z => (z,z)) a ((hasFDerivAt_id (𝕜 := ℝ) _).prodMk (hasFDerivAt_id (𝕜 := ℝ) a))).fderiv
  rw [he.fderiv_eq,fderiv_id] at hi
  have hx : D (v,v) = v := (DFunLike.congr_fun hi v).symm
  have hq : (R.two p ∘ fun z => (a,z)) = Change.transition E E (R.s p) p p := by
    funext z
    change e (R.s (e.symm (e p)) (e.symm z)) = _
    rw [e.left_inv hs]
    rfl
  have hk := (hd.comp (f := fun z => (a,z)) a ((hasFDerivAt_const a a).prodMk (hasFDerivAt_id (𝕜 := ℝ) a))).fderiv
  rw [hq] at hk
  have hm : D (0,v) = -v := (DFunLike.congr_fun hk v).symm.trans
    (Reflection.reverses (R.point p) hs v)
  change D (v,0) = _
  rw [show (v,(0:E)) = (v,v) - (0,v) by simp,map_sub,hx,hm,sub_neg_eq_add]
end Reflections

end
end PolarHeat.Riemann
