/-
Residual calculus for trial kernels singular at the initial time.
-/
import PolarHeat.HeatStrips

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ, E) x)]

variable {u v f g : ℝ → X → ℝ} {t : ℝ}

/-- A trial kernel can be singular at the initial time. Its residual
is computed on the open half-line. -/
structure Trial (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    (u f : ℝ → X → ℝ) : Prop where
  continuous : ContinuousOn (Function.uncurry u) (Set.Ioi (0:ℝ) ×ˢ Set.univ)
  residual : ContinuousOn (Function.uncurry f) (Set.Ioi (0:ℝ) ×ˢ Set.univ)
  twice : ∀ t, 0 < t → Twice E (u t)
  equation : ∀ t, 0 < t → ∀ x, HasDerivAt (fun r => u r x)
    (laplacian E (u t) x + f t x) t

namespace Trial

lemma time (h : Trial E u f) (ht : 0 < t) : Continuous (u t) :=
  h.continuous.comp_continuous (continuous_const.prodMk continuous_id)
    (fun x => ⟨ht,Set.mem_univ x⟩)

lemma force (h : Trial E u f) (ht : 0 < t) : Continuous (f t) :=
  h.residual.comp_continuous (continuous_const.prodMk continuous_id)
    (fun x => ⟨ht,Set.mem_univ x⟩)

lemma sub (h : Trial E u f) (k : Trial E v g) : Trial E (u-v) (f-g) where
  continuous := h.continuous.sub k.continuous
  residual := h.residual.sub k.residual
  twice s hs := (h.twice s hs).sub (k.twice s hs)
  equation s hs x := by
    change HasDerivAt (fun r => u r x - v r x)
      (laplacian E (fun y => u s y - v s y) x + (f s x - g s x)) s
    rw [laplacian_sub (h.twice s hs) (k.twice s hs),sub_add_sub_comm]
    exact (h.equation s hs x).sub (k.equation s hs x)

lemma multiply (h : Trial E u f) {a d : ℝ → ℝ} (hd : ∀ t, 0 < t → HasDerivAt a (d t) t)
    (hc : ContinuousOn d (Set.Ioi 0)) :
    Trial E (fun t x => a t * u t x) (fun t x => a t * f t x + d t * u t x) where
  continuous := ((show ContinuousOn a (Set.Ioi 0) from fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt).comp continuous_fst.continuousOn
      (fun _ h => h.1)).mul h.continuous
  residual := (((show ContinuousOn a (Set.Ioi 0) from fun t ht =>
    (hd t ht).continuousAt.continuousWithinAt).comp continuous_fst.continuousOn
      (fun _ h => h.1)).mul h.residual).add
      ((hc.comp continuous_fst.continuousOn (fun _ h => h.1)).mul h.continuous)
  twice t ht x := contDiffAt_const.mul (h.twice t ht x)
  equation t ht x := by
    rw [laplacian_smul (h.twice t ht),show a t * laplacian E (u t) x +
      (a t * f t x + d t * u t x) = d t * u t x + a t * (laplacian E (u t) x + f t x) by ring]
    exact (hd t ht).mul (h.equation t ht x)

lemma advance {s : ℝ} (h : Trial E u f) (hs : 0 < s) (t : ℝ) :
    Forced E (fun r => u (s+r)) (fun r => f (s+r)) t ∧
    ContinuousOn (Function.uncurry (fun r => f (s+r))) (Set.Icc 0 t ×ˢ Set.univ) := by
  have hc : Continuous (fun z : ℝ × X => (s+z.1,z.2)) := by fun_prop
  have hm : Set.MapsTo (fun z : ℝ × X => (s+z.1,z.2))
      (Set.Icc 0 t ×ˢ Set.univ) (Set.Ioi 0 ×ˢ Set.univ) :=
    fun z hz => ⟨add_pos_of_pos_of_nonneg hs hz.1.1,hz.2⟩
  refine ⟨⟨h.continuous.comp hc.continuousOn hm,fun r hr =>
    h.twice _ (add_pos hs hr.1),?_⟩,h.residual.comp hc.continuousOn hm⟩
  intro r hr x
  have hh := (h.equation _ (add_pos hs hr.1) x).comp_of_eq r ((hasDerivAt_id' r).const_add s) rfl
  rw [mul_one] at hh
  exact hh

end Trial
end
end PolarHeat.Riemann
