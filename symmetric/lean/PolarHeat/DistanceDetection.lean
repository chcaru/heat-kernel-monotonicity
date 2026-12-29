/-
The initial derivative of half squared distance separates nearby endpoints uniformly in the pole.
-/
import PolarHeat.GradientDetection

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]


open Geometry

variable [IsManifold 𝓘(ℝ,E) ∞ X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open scoped unitInterval ENNReal
open Geometry.GeodesicFamily

variable [IsRiemannianManifold 𝓘(ℝ,E) X]
    {x : X} {U : E × E → C(I,E × E)} {L : E × E → E × E}

variable [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]


namespace Join

theorem obs_near (H : Geometry.Normal (chartForm x) (chartAt E x x) U L) :
    ∀ᶠ ab : X × X in 𝓝 (x,x),
      (chartAt E x).symm (chartAt E x ab.1) = ab.1 ∧
      (chartAt E x).symm (chartAt E x ab.2) = ab.2 ∧
      Positive (chartForm x (chartAt E x ab.1)) ∧
      let p := (chartAt E x ab.1,chartAt E x ab.2)
      endpoints U (L p) = p ∧
        HasFDerivAt (obs x ab.2) (-(chartForm x p.1 (L p).2)) p.1 := by
  let e := chartAt E x
  have hs := mem_chart_source E x
  have hc := e.continuousAt hs
  have hp : Tendsto (fun ab : X × X => (e ab.1,e ab.2)) (𝓝 (x,x)) (𝓝 (e x,e x)) :=
    (hc.comp continuousAt_fst).prodMk_nhds (hc.comp continuousAt_snd)
  filter_upwards [hp.eventually H.endpoints_eq,hp.eventually (halfSquare_smooth x),
    hp.eventually (halfSquare_first H),prod_mem_nhds (e.open_source.mem_nhds hs)
      (e.open_source.mem_nhds hs)] with ab hd hr he hu
  refine ⟨e.left_inv hu.1,e.left_inv hu.2,positive_chart (e.map_source hu.1),hd,?_⟩
  have hh : HasFDerivAt (fun y : E => (y,e ab.2)) (ContinuousLinearMap.inl ℝ E E) (e ab.1) :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  rw [obs_formula x hu.2]
  convert! ((hr.differentiableAt (by simp)).hasFDerivAt.comp (e ab.1) hh) using 1
  ext w
  exact (he w).symm

theorem detect (x : X) : ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
    Detect (chartAt E x).symm (chartAt E x) V := by
  obtain ⟨U,L,H⟩ := metric_normal (E := E) x
  obtain ⟨A,B,hA,hx,hB,hy,hs⟩ := mem_nhds_prod_iff'.mp (obs_near H)
  let V := A ∩ B
  have h (a b : X) (ha : a ∈ V) (hb : b ∈ V) := hs (a := (a,b)) ⟨ha.1,hb.2⟩
  refine ⟨V,hA.inter hB,⟨hx,hy⟩,⟨fun a ha => (h a a ha ha).1,
    fun a ha b hb => (h a b ha hb).2.2.2.2.differentiableAt,?_⟩⟩
  intro a ha b hb c hc he
  let e := chartAt E x
  obtain ⟨_,ib,pos,lb,db⟩ := h a b ha hb
  obtain ⟨_,ic,_,lc,dc⟩ := h a c ha hc
  have hl : L (e a,e b) = L (e a,e c) := by
    refine Prod.ext ?_ ?_
    · exact (congrArg Prod.fst lb).trans (congrArg Prod.fst lc).symm
    exact pos.invertible.injective (neg_injective (db.fderiv.symm.trans (he.trans dc.fderiv)))
  have ht : e b = e c := congrArg Prod.snd
    (lb.symm.trans ((congrArg (endpoints U) hl).trans lc))
  exact ib.symm.trans ((congrArg e.symm ht).trans ic)

end Join

end
end PolarHeat.Riemann
