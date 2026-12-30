/-
Simultaneous weak coordinate order on the closed simplex and strict metric order.
-/
import PolarHeat.OrderedSegment
import PolarHeat.KernelWalls

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

variable {n : ι → ℕ}

variable {k : ℕ} {f : Fin (k+1) → V}

namespace Ordered

open MeasureTheory
variable {X : Type} [MetricSpace X] [MeasurableSpace X] {μ : Measure X}
    {K : ℝ → X → X → ℝ} {M : LocalFlats X L} {G : ℝ → V → ℝ}
    (p : SpectralSpace M μ K G)

/-- Derivative signs at all points, including corners, imply the finite comparison. -/
def Compared (f : Fin (k+1) → V) (G : ℝ → V → ℝ) :=
  ∀ t, 0 < t →
    (∀ x ∈ region (panels f), ∀ v ∈ orthant f, fderiv ℝ (G t) x v ≤ 0) ∧
    ∀ x ∈ region (panels f), ∀ y ∈ region (panels f),
      (∀ i, ⟪f i,x⟫ ≤ ⟪f i,y⟫) → G t y ≤ G t x

variable [FiniteDimensional ℝ V]
include p

theorem coordinate_order (h : PolarData L R G) (hf : Frame f) (hs : space f = ⊤)
    (hl : ∀ x ∈ region (panels f), x ∈ L → x = 0)
    (he : Equation (panels f) R G)
    (hm : ∀ x, InteriorPoint (panels f) x → Mixed f R x) :
    Compared f G ∧ ∀ t, 0 < t → StrictlyDecreases (K t) := by
  have hd (t : ℝ) (ht : 0 < t) := (p.regular.1.smooth t ht).differentiable one_ne_zero
  have A := panels_admissible hf hs hm
  have hb := h.bounds A.compact hl
  obtain ⟨r,-,hn,ha⟩ := hb.estimates
  have h₀ := hn.initial hf hs hd he.mirror hb.pos ha
  constructor
  · intro t ht
    have hg := fun x hx v hv => he.nonpos (joint p) A h₀ ht (x := x) hx (p := v) hv
    exact ⟨hg,fun _ hx _ hy => compare_values (hd t ht) hg hs hx hy⟩
  exact fun t ht => panels_order p hf hs he
    (fun _ hw => wall_allowed p hw one_pos (he.mirror 1 one_pos _ hw)) hm hb ht

theorem tested [CompactSpace X] (h : PolarData L R G) (d : PanelTests f L R) :
    Compared f G ∧ ∀ t, 0 < t → StrictlyDecreases (K t) := by
  have H : Heat R G := ⟨joint p,h.normal,h.equation⟩
  have he := H.enlarge p h.germ (d.frame.panels_interior (half_pos (d.frame.pos 0)) (by ring))
    (fun i x hx => h.roots.free (d.free x hx) i) d.allowed
    (fun w hw => h.roots.permutes (d.invariant w hw))
  exact coordinate_order p h d.frame d.span d.alone he fun x hx => mixed_mass (d.mixed x hx)

end Ordered

end
end PolarHeat.Harmonic
