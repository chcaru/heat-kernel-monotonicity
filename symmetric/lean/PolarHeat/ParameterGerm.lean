/-
A local formula in the parameter and continuous measurements of a compact index, stable under parameter derivatives.
-/
import PolarHeat.UniformParameter

open Filter Metric
open scoped ContDiff Topology

namespace PolarHeat.Geometry
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

namespace Vary

variable {G X : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [TopologicalSpace X]
    {s : Set E} {f : E → X → F} {x : E} {y : X} {m : ℕ}

def Regular (G : Type) [NormedAddCommGroup G] [NormedSpace ℝ G]
    (m : ℕ) (f : E → X → F) (x : E) (y : X) : Prop :=
  ∃ (p : X → G) (H : E × G → F), ContinuousAt p y ∧ ContDiffAt ℝ m H (x,p y) ∧
    ∀ᶠ q in 𝓝 (x,y), f q.1 q.2 = H (q.1,p q.2)

def vertical (f : E → X → F) (x : E) (y : X) := fderiv ℝ (fun p => f p y) x

lemma Regular.cont (h : Regular G m f x y) : ContinuousAt (Function.uncurry f) (x,y) := by
  obtain ⟨p,H,hp,hH,he⟩ := h
  have hc := hH.continuousAt.comp (x := (x,y)) (f := fun q : E × X => (q.1,p q.2))
    (continuousAt_fst.prodMk (hp.comp continuousAt_snd))
  exact hc.congr (he.mono fun _ h => h.symm)

lemma along {p : X → G} {H : E × G → F} (hd : DifferentiableAt ℝ H (x,p y))
    (he : ∀ᶠ q in 𝓝 (x,y), f q.1 q.2 = H (q.1,p q.2)) :
    HasFDerivAt (fun z => f z y)
      ((fderiv ℝ H (x,p y)).comp (ContinuousLinearMap.inl ℝ E G)) x := by
  have ht : Tendsto (fun z => (z,y)) (𝓝 x) (𝓝 (x,y)) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  exact (hd.hasFDerivAt.comp (f := fun z => (z,p y)) x
    ((hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const (p y) x))).congr_of_eventuallyEq
    (ht.eventually he)

lemma Regular.step (h : Regular G (m+1) f x y) :
    Regular G m (vertical f) x y ∧ HasFDerivAt (fun z => f z y) (vertical f x y) x := by
  obtain ⟨p,H,hp,hH,he⟩ := h
  have hd := hH.fderiv_right (m := m) (by simp)
  refine ⟨⟨p,_,hp,hd.clm_comp (contDiffAt_const (c := ContinuousLinearMap.inl ℝ E G)),?_⟩,
    (along (hH.differentiableAt (by simp)) he).differentiableAt.hasFDerivAt⟩
  have hc : ContinuousAt (fun q : E × X => (q.1,p q.2)) (x,y) :=
    continuousAt_fst.prodMk (hp.comp continuousAt_snd)
  filter_upwards [hc.eventually (hH.eventually (by simp)),he.eventually_nhds] with q hq he'
  exact (along (hq.differentiableAt (by simp)) he').fderiv
end Vary
end
end PolarHeat.Geometry
