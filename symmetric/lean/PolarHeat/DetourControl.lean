/-
Integrate the cutoff penalty against a classical heat kernel and apply the power barrier.
-/
import PolarHeat.ActionPenalty
import PolarHeat.WeightedCutoff
import PolarHeat.WindowDerivative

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

namespace Window

variable (w : Window E φ g U)

include w
variable {j b l : ℕ}

variable [CompactSpace X] [MeasurableSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K) (c : Truncation χ) (hs : tsupport χ ⊆ U)
include k c hs

open Real Reflections
variable [BorelSpace X] (M : Symmetric E X) {ρ : ℝ}
include M

theorem off_control (ha : a ∈ U) (hg : GapAt φ χ a ρ) (hp : 0 < ρ)
    (hf : ErrorForm U χ n j f) (hi : InteriorError U χ n j f)
    (hn : j + b < n) (hd : halfDim T < b) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ ball (φ a) ρ, ∀ z,
      Residual E μ K t x (push φ U f) z →
        |z| ≤ t^(b+1) * push φ U (cutoff g χ (b+1)) t x +
          t * exp (-((‖a‖+2*ρ)^2)/(4*t)) := by
  obtain ⟨R,C,h⟩ := w.trial c hs hd
  obtain ⟨m,_,h₀⟩ := h.initial k (M.fundamental k).2.1
  have hh := w.push_fades c hs hf.1 (hf.fades w.domain w.normalized c hs hn hd)
  have hF (s) (hs : 0 < s) : Continuous (push φ U f s) := by
    apply continuous_iff_continuousAt.mpr
    exact fun y => (hh.1 s hs y).comp (f := fun x => (s,x))
      (continuousAt_const.prodMk continuousAt_id)
  obtain ⟨δ,hδ,hv⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h.bound
  have h₁ := w.weighted k c hs M ha hg hp hf hi hn (b+1)
  have h₂ := w.weighted k c hs M ha hg hp (defect_form w.normalized c (b+1) U)
    (defect_interior w.normalized c (b+1) U) (by omega : 1+b < b+1+1) (b+1)
  filter_upwards [h₁,h₂,Ioo_mem_nhdsGT (lt_min hδ one_pos)] with t H₁ H₂ ht x hx z hz
  refine hz.power (fun s hs => hF s hs.1) h.toTrial h₀ k ht.1 (lt_min_iff.mp ht.2).2.le b
    (fun _ hs y => (hv ⟨hs.1,hs.2.trans (lt_min_iff.mp ht.2).1⟩ y).1) ?_
  intro s hs'
  have e₁ := action_penalty k (hF s hs'.1) (h.time hs'.1) (sub_pos.mpr hs'.2) (H₁ s hs' x hx)
  have e₂ := action_penalty k (h.force hs'.1) (h.time hs'.1) (sub_pos.mpr hs'.2) (H₂ s hs' x hx)
  linarith only [e₁,e₂]
end Window
end
end PolarHeat.Riemann
