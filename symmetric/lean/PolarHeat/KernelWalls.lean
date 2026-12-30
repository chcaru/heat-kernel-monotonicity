/-
A wall preserving a single pole profile preserves the period lattice.
-/
import PolarHeat.SimplexWalls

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

include p in
lemma peaks (ht : 0 < t) : G t x = G t 0 ↔ x ∈ L := by
  refine ⟨fun he => by_contra (fun h => (p.peak ht x h).ne he),fun hx => ?_⟩
  simpa using (p.periodic t ht x x hx).symm

include p in
theorem wall_allowed {w : Mirror V} (hw : w ∈ panels f)
    (ht : 0 < t) (h : ∀ x, G t (w.flip x) = G t x) : w.Allowed L := by
  have hp (x) (hx : x ∈ L) : w.flip x ∈ L := (peaks p ht).mp
    ((h x).trans ((peaks p ht).mpr hx))
  have hs : w.k • w.n ∈ L := by simpa [Mirror.flip] using hp 0 L.zero_mem
  refine ⟨?_,fun z hz => ?_⟩
  · rcases hw with rfl|rfl|⟨i,rfl⟩
    · exact Or.inr ⟨rfl,by simpa using L.neg_mem hs⟩
    · exact Or.inl rfl
    exact Or.inl rfl
  simpa only [Mirror.flip,add_sub_cancel_right] using L.sub_mem (hp z hz) hs

end Ordered

end
end PolarHeat.Harmonic
