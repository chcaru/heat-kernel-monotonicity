/-
Every weighted root symmetry preserving the periods fixes the pole solution, including on removable walls.
-/
import PolarHeat.PoleGerm
import PolarHeat.DirectCriterion

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {u : Field V}
    {F : Set (Mirror V)} {x c p : V} {z : ℝ × V}

variable {L : Submodule ℤ V} {G H : ℝ → V → ℝ} {t a δ : ℝ}


variable {w : Mirror V}

lemma Heat.linear_bound (h : Heat R G) (hc : Free R c) (hl : CellCompact L)
    (hg : PoleGerm L G) (hp : ∀ t, 0 < t → Periodic L (G t))
    (hw : w.Allowed L) (hr : Permutes R w.linear) (ht : 0 < t) (x : V) :
    G t (w.linear x) ≤ G t x := by
  have ha (a : ℝ) (h' : 0 < a) : G t (w.linear x) - (1+a)*G t x ≤ a := by
    refine ((h.rotate hr).sub h (1+a)).max hc hl ?_ (hg.small hw hl h') ht x
    intro s hs y z hz
    simp only [scaledDiff,Function.comp_apply,map_sub,hp s hs _ _ hz,hp s hs _ _ (hw.2 z hz)]
  have e : Tendsto (fun a : ℝ => G t (w.linear x) - (1+a)*G t x)
      (𝓝[>] 0) (𝓝 (G t (w.linear x) - G t x)) := by
    simpa [ContinuousWithinAt] using (show Continuous (fun a : ℝ => G t (w.linear x) - (1+a)*G t x)
      by fun_prop).continuousWithinAt (s := Set.Ioi 0) (x := 0)
  exact sub_nonpos.mp (le_of_tendsto_of_tendsto e (tendsto_id.mono_left nhdsWithin_le_nhds)
    (Eventually.mono self_mem_nhdsWithin fun a h' => ha _ h'))

theorem Heat.flip (h : Heat R G) (hc : Free R c) (hl : CellCompact L)
    (hg : PoleGerm L G) (hp : ∀ t, 0 < t → Periodic L (G t))
    (hw : w.Allowed L) (hr : Permutes R w.linear) (ht : 0 < t) (x : V) :
    G t (w.flip x) = G t x := by
  have he := h.linear_bound hc hl hg hp hw hr ht
  have hn := he (w.linear x)
  rw [Mirror.invol] at hn
  rw [Mirror.flip,← sub_neg_eq_add,hp t ht _ _ (L.neg_mem hw.shift)]
  exact (he x).antisymm hn

open MeasureTheory

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X]
    {μ : Measure X} {M : LocalFlats X L} {K : ℝ → X → X → ℝ}

theorem Heat.enlarge (p : SpectralSpace M μ K G) (h : Heat R G) (hg : PoleGerm L G)
    (hf : ∃ c, InteriorPoint F c) (hs : ∀ i, Regular F (R i))
    (hw : ∀ w ∈ F, w.Allowed L) (hr : ∀ w ∈ F, Permutes R w.linear) : Equation F R G := by
  obtain ⟨c,hc⟩ := hf
  have hc' : Free R c := fun i => hs i c hc
  exact ⟨hs,h.normal,fun _ ht w e =>
    h.flip hc' (compact_cell p.axis) hg p.periodic (hw w e) (hr w e) ht,
    fun t ht x hx => h.equation t ht x (fun i => hs i x hx)⟩
end
end PolarHeat.PDE
