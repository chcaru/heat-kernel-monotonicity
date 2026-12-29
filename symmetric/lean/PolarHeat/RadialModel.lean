/-
Inputs for the polar heat model. The enlarged symmetries and the derivative signs are conclusions.
-/
import PolarHeat.PanelOrder
import PolarHeat.MixedMass

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {u : Field V}
    {F : Set (Mirror V)} {x c p : V} {z : ℝ × V}

variable {n : ℕ} {f : Fin (n+1) → V} {G : ℝ → V → ℝ} {t r : ℝ}


variable {L : Submodule ℤ V}

structure PolarData (L : Submodule ℤ V) (R : ι → Factor V) (G : ℝ → V → ℝ) : Prop where
  roots : Simple R
  germ : PoleGerm L G
  positive : ∀ t, 0 < t → ∀ x, 0 < G t x
  localEstimate : ∃ r, 0 < r ∧ NearSource G r
  away : ∀ x ∉ L, Tendsto (fun p : ℝ × V => ‖fderiv ℝ (G p.1) p.2‖)
    ((𝓝[>] (0:ℝ)) ×ˢ 𝓝 x) (𝓝 0)
  normal : ∀ t, 0 < t → ∀ i x, (R i).Singular x → fderiv ℝ (G t) x (R i).a = 0
  equation : ∀ t, 0 < t → ∀ x, Free R x →
    HasDerivAt (fun s => G s x) (radialOp R (G t) x) t

lemma PolarData.bounds (h : PolarData L R G) (hk : IsCompact (region F))
    (hl : ∀ x ∈ region F, x ∈ L → x = 0) : SourceBounds G F := by
  obtain ⟨r,hr,hn⟩ := h.localEstimate
  refine ⟨h.positive,r,hr,hn,?_⟩
  intro ε hε
  have hs := hk.inter_right (isClosed_le (continuous_const (y := r)) continuous_norm)
  have he : ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ region F ∩ {x | r ≤ ‖x‖}, ‖fderiv ℝ (G t) x‖ ≤ ε := by
    apply compact_uniform hs
    rintro x ⟨hx,hb⟩
    have hh : x ∉ L := by
      intro hz
      change r ≤ ‖x‖ at hb
      rw [hl x hx hz,norm_zero] at hb
      exact hr.not_ge hb
    exact ((h.away _ hh).eventually (gt_mem_nhds hε)).mono fun _ he => le_of_lt he
  exact he.mono fun t ht x hx hxr => ht x ⟨hx,hxr⟩

structure PanelTests (f : Fin (n+1) → V) (L : Submodule ℤ V) (R : ι → Factor V) : Prop where
  frame : Frame f
  span : space f = ⊤
  alone : ∀ x ∈ region (panels f), x ∈ L → x = 0
  allowed : ∀ w ∈ panels f, w.Allowed L
  invariant : ∀ w ∈ panels f, InvariantMass R w.linear
  free : ∀ x, InteriorPoint (panels f) x → mass R (bad x) = 0
  mixed : ∀ x, InteriorPoint (panels f) x → ∀ i j, i ≠ j →
    0 ≤ mass R (mixedTest x (f i) (f j))

open MeasureTheory

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    {μ : Measure X} {M : LocalFlats X L} {K : ℝ → X → X → ℝ}

theorem PolarData.order (h : PolarData L R G) (p : SpectralSpace M μ K G)
    (d : PanelTests f L R) (ht : 0 < t) : StrictlyDecreases (K t) := by
  have H : Heat R G := ⟨joint p,h.normal,h.equation⟩
  have he := H.enlarge p h.germ (d.frame.panels_interior (half_pos (d.frame.pos 0)) (by ring))
    (fun i x hx => h.roots.free (d.free x hx) i) d.allowed
    (fun w hw => h.roots.permutes (d.invariant w hw))
  exact panels_order p d.frame d.span he d.allowed (fun x hx => mixed_mass (d.mixed x hx))
    (h.bounds (panels_compact d.frame d.span) d.alone) ht

omit [FiniteDimensional ℝ V] in
lemma chamber_alone (D : Chamber L) (x : V) (hx : x ∈ region D.F) (hl : x ∈ L) : x = 0 := by
  obtain ⟨r,hr,hl',hb⟩ := D.size
  exact by_contradiction fun hn => by linarith [hb x hx (D.supported _ hl),hl' _ hl hn]
end
end PolarHeat.PDE
