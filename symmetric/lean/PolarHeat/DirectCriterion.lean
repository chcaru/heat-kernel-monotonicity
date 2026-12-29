/-
Polar criterion with a point source, via the heat expansion and an initial gradient envelope.
-/
import PolarHeat.SpectralSpace
import PolarHeat.PropagationLimit
import PolarHeat.PolarOrder

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {u : Field V}
    {F : Set (Mirror V)} {x c p : V} {z : ℝ × V}


open MeasureTheory

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {L : Submodule ℤ V} {M : LocalFlats X L} {K : ℝ → X → X → ℝ}
    {G : ℝ → V → ℝ} {P : Set V} {t : ℝ}

theorem joint (p : SpectralSpace M μ K G) :
    ContDiffOn ℝ ∞ (Function.uncurry G) {z | 0 < z.1} := by
  obtain ⟨B,hB⟩ := p.expansion
  exact B.spectrum.joint.congr (fun z hz => congrFun (hB z.1 hz) z.2)

theorem Equation.order (h : Equation F R G) (p : SpectralSpace M μ K G)
    (A : Admissible F P R) (hz : (0 : V) ∈ region F) (hi : region F ⊆ P)
    (hw : ∀ w ∈ F, w.Allowed L) (h0 : InitialBound F P G)
    (ht : 0 < t) : StrictlyDecreases (K t) := by
  have hc := (p.regular.1.smooth t ht)
  obtain ⟨c,hc'⟩ := A.interior
  have hs (w) (h' : w ∈ F) (hk : w.k = 0) (x) : G t (w.linear x) = G t x := by
    simpa only [Mirror.flip,hk,zero_smul,add_zero] using h.mirror t ht w h' x
  apply p.strict ht
  intro x hx
  obtain ⟨y,hy,he⟩ := fold_ray hc.continuous hs hc' hw hx
  have hd (a : ℝ) : HasDerivAt (fun b : ℝ => G t (b • y)) (fderiv ℝ (G t) (a • y) y) a := by
    have e := (hc.differentiable one_ne_zero (a • y)).hasFDerivAt.comp_hasDerivAt a
      ((hasDerivAt_id' a).smul_const y)
    simpa [Function.comp_def] using e
  simp_rw [← he]
  exact antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc ..)
    (fun a _ => (hd a).continuousAt.continuousWithinAt)
    (fun a _ => (hd a).hasDerivWithinAt)
    (fun a ha => h.nonpos (joint p) A h0 ht (region_ray hy hz (interior_subset ha)) (hi hy))
end
end PolarHeat.PDE
