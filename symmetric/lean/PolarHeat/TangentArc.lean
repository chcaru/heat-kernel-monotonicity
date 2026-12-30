/-
Realize each tangent vector by a differentiable curve and test its velocity against smooth functions.
-/
import PolarHeat.RiemannNormal

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

/-- A differentiable curve through a prescribed point with a specified tangent.
The velocity equality uses the underlying model vector to avoid transport. -/
structure Arc (x : X) (c : ℝ → X) (v : TangentSpace 𝓘(ℝ,E) x) : Prop where
  start : c 0 = x
  diff : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0
  slope : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0 1 : E) = v

variable {E} {x : X} {c : ℝ → X} {v : TangentSpace 𝓘(ℝ,E) x}

theorem Arc.test {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : Arc E x c v) {f : X → F} (hf : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,F) ∞ f) :
    HasDerivAt (fun t => f (c t)) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) f x v) 0 := by
  have hd := (hf (c 0)).mdifferentiableAt (by simp)
  have he := mfderiv_comp (0 : ℝ) hd h.diff
  rw [mfderiv_eq_fderiv] at he
  have ht := (mdifferentiableAt_iff_differentiableAt.mp
    (hd.comp _ h.diff)).hasDerivAt
  have hs := h.start
  subst x
  have hv := h.slope
  subst v
  rw [deriv,he] at ht
  exact ht

theorem arc_of_diff (hc : c 0 = x) (hd : MDifferentiableAt 𝓘(ℝ,ℝ) 𝓘(ℝ,E) c 0) :
    ∃ w, Arc E x c w := ⟨_,hc,hd,rfl⟩

theorem arc_exists [IsManifold 𝓘(ℝ,E) ∞ X] (x : X) (v : TangentSpace 𝓘(ℝ,E) x) :
    ∃ c, Arc E x c v := by
  let C := chartAt E x
  have hx : x ∈ C.source := mem_chart_source E x
  have hi : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C.symm (C x) :=
    contMDiffOn_chart_symm.contMDiffAt (C.open_target.mem_nhds (C.map_source hx))
  have hc : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ C x :=
    contMDiffOn_chart.contMDiffAt (C.open_source.mem_nhds hx)
  have he : C.symm ∘ C =ᶠ[𝓝 x] id := by
    filter_upwards [C.open_source.mem_nhds hx] with y hy using C.left_inv hy
  have h := mfderiv_comp x (hi.mdifferentiableAt (by simp)) (hc.mdifferentiableAt (by simp))
  rw [he.mfderiv_eq,mfderiv_id] at h
  let w : E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) C x v
  let a := fun t : ℝ => C x + t • w
  have h0 : a 0 = C x := by simp [a]
  have ha : HasDerivAt a w 0 := by
    simpa [a] using ((hasDerivAt_id' (0:ℝ)).smul_const w).const_add (C x)
  have hm := mdifferentiableAt_iff_differentiableAt.mpr ha.differentiableAt
  rw [← h0] at hi
  refine ⟨C.symm ∘ a,by rw [Function.comp_apply,h0,C.left_inv hx],
    (hi.mdifferentiableAt (by simp)).comp _ hm,?_⟩
  rw [mfderiv_comp (0:ℝ) (hi.mdifferentiableAt (by simp)) hm]
  have hv : (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) a 0 1 : E) = w := by
    rw [mfderiv_eq_fderiv]
    exact ha.deriv
  change mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) C.symm (a 0) (mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) a 0 1) = _
  rw [hv,h0]
  exact (DFunLike.congr_fun h v).symm

end
end PolarHeat.Riemann
