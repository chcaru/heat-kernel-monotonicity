/-
Differentiation in a Euclidean parameter with a compact manifold of evaluation points.
-/
import PolarHeat.PathOperator
import PolarHeat.IntrinsicVolume

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

open Manifold
open scoped Manifold
namespace Parameter

variable {G X : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace X]
    [ChartedSpace G X] [CompactSpace X]
    {s : Set E} {f : E → C(X,F)} {x : E}

def localForm (G : Type) [NormedAddCommGroup G] [ChartedSpace G X]
    (f : E → C(X,F)) (y : X) (z : E × G) : F := f z.1 ((chartAt G y).symm z.2)

def Smooth (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G] [ChartedSpace G X]
    (f : E → C(X,F)) (s : Set E) : Prop :=
  ∀ y : X, ∀ x ∈ s, ∀ w ∈ (chartAt G y).target,
    ContDiffAt ℝ ∞ (localForm G f y) (x,w)

omit [NormedSpace ℝ E] [NormedSpace ℝ G] [NormedSpace ℝ F] [CompactSpace X] in
lemma continuous_param (G : Type) [NormedAddCommGroup G] [ChartedSpace G X]
    {p : E → X → F} (h : ∀ y : X, ∀ x ∈ s, ∀ w ∈ (chartAt G y).target,
      ContinuousAt (fun z : E × G => p z.1 ((chartAt G y).symm z.2)) (x,w)) :
    ∀ x ∈ s, ∀ y : X, ContinuousAt (Function.uncurry p) (x,y) := by
  intro x hx y
  let e := chartAt G y
  have hy := mem_chart_source G y
  have hc := continuousAt_fst.prodMk ((e.continuousAt hy).comp
    (continuousAt_snd (p := (x,y))))
  apply ((h y x hx _ (e.map_source hy)).comp (f := fun p : E × X => (p.1,e p.2)) hc).congr
  filter_upwards [continuousAt_snd.eventually (e.open_source.mem_nhds hy)] with q hq
  exact congrArg (p q.1) (e.left_inv hq)

omit [CompactSpace X] in
lemma Smooth.cont (h : Smooth G f s) : ContinuousOn f s := by
  refine ContinuousMap.continuousOn_of_continuousOn_uncurry f ?_
  rintro ⟨x,y⟩ hx
  exact (continuous_param G (p := fun z t => f z t)
    (fun y z hz t ht => (h y z hz t ht).continuousAt) x hx.1 y).continuousWithinAt

omit [CompactSpace X] in
lemma pointwise (h : Smooth G f s) (hx : x ∈ s) (y : X) (w : G) (hw : w ∈ (chartAt G y).target) :
    HasFDerivAt (fun z => f z ((chartAt G y).symm w))
      ((fderiv ℝ (localForm G f y) (x,w)).comp (ContinuousLinearMap.inl ℝ E G)) x :=
  ((h y x hx w hw).differentiableAt (by simp)).hasFDerivAt.comp (f := fun t : E => (t,w)) x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const w x))

def partialD (f : E → C(X,F)) (x : E) (y : X) := fderiv ℝ (fun z => f z y) x

omit [CompactSpace X] in
lemma derivative_chart (ho : IsOpen s) (h : Smooth G f s) (hx : x ∈ s)
    (y : X) (w : G) (hw : w ∈ (chartAt G y).target) :
    ContDiffAt ℝ ∞ (fun p : E × G => partialD f p.1 ((chartAt G y).symm p.2)) (x,w) := by
  have hd := (h y x hx w hw).fderiv_right (m := ∞) (by simp)
  apply (hd.clm_comp (contDiffAt_const (c := ContinuousLinearMap.inl ℝ E G))).congr_of_eventuallyEq
  filter_upwards [prod_mem_nhds (ho.mem_nhds hx) ((chartAt G y).open_target.mem_nhds hw)] with p hp
  exact (pointwise h hp.1 y p.2 hp.2).fderiv

omit [CompactSpace X] in
theorem partial_exists (ho : IsOpen s) (h : Smooth G f s) :
    ∃ D : E → C(X,E →L[ℝ] F), Smooth G D s ∧
      ∀ x ∈ s, ∀ y, HasFDerivAt (fun z => f z y) (D x y) x := by
  have hc x (hx : x ∈ s) : Continuous (partialD f x) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    have ht := continuous_param G (p := partialD f)
      (fun y z hz w hw => (derivative_chart ho h hz y w hw).continuousAt) x hx y
    exact ht.comp (f := fun y => (x,y)) (continuousAt_const.prodMk continuousAt_id)
  classical
  let D := fun x => if hx : x ∈ s then (⟨partialD f x,hc x hx⟩ : C(X,E →L[ℝ] F)) else 0
  refine ⟨D,?_,?_⟩
  · intro y x hx w hw
    apply (derivative_chart ho h hx y w hw).congr_of_eventuallyEq
    filter_upwards [continuousAt_fst.eventually (ho.mem_nhds hx)] with p hp
    change p.1 ∈ s at hp
    simp only [localForm,D,dif_pos hp]
    rfl
  intro x hx y
  have h1 := mem_chart_source G y
  have hd := pointwise h hx y _ ((chartAt G y).map_source h1)
  rw [(chartAt G y).left_inv h1] at hd
  simp only [D,dif_pos hx]
  exact hd.differentiableAt.hasFDerivAt

end Parameter
end
end PolarHeat.Geometry
