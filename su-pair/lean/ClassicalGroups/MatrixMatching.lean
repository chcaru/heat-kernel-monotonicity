/-
The criterion in matrix coordinates with finite labels for the critical levels.
-/
import ClassicalGroups.LevelLift

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set


variable {G : Type} [Group G] [TopologicalSpace G]
  {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {L : Submodule ℝ A}

open FirstFoot.MetricHeat

namespace MatrixData

variable (D : MatrixData G L)

variable [IsTopologicalGroup G] [CompactSpace G]


theorem matching {C : Set G} {f h : G → ℝ} {F H : A → ℝ}
    (sf : ContDiff ℝ ∞ F) (sh : ContDiff ℝ ∞ H)
    (hf : ∀ x, F (D.rep x) = f x) (hh : ∀ x, H (D.rep x) = h x)
    (fi : ∀ g x, f (g*x*g⁻¹) = f x) (hi : ∀ g x, h (g*x*g⁻¹) = h x)
    (m : ℕ) (c : G → ℕ) (hc : ∀ x ∈ C, c x ≤ m)
    (he : ∀ s ∈ Scene.segment, ∀ x ∈ C, ∀ y ∈ C, Scene.mix f h s x = Scene.mix f h s y ↔ c x = c y)
    (crit : ∀ s ∈ Scene.segment, ∀ g, D.scene.diff (Scene.mix F H s) (D.rep g) = 0 ↔ g ∈ C)
    (hn : ∀ s ∈ Scene.segment, ∀ g ∈ C, ∀ᶠ X : L in 𝓝 0,
      D.scene.diff (D.scene.diff (Scene.mix F H s)) (D.rep g) X = 0 →
        D.rep g * NormedSpace.exp (X:A) ∈ D.rep '' C) :
    LevelMatch D.rep C f h := by
  have lev : D.scene.Levels (D.rep '' C) F H := by
    refine D.scene.ranked m (fun g : C => c g) (fun g => D.rep g) (fun g => hc _ g.property) ?_ ?_
    · rintro _ ⟨_,x,hx,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
    intro s hs x y
    simpa only [Scene.mix,hf,hh] using he s hs _ x.property _ y.property
  have hq : ∀ s ∈ Scene.segment, ∀ X ∈ D.scene.K,
      D.scene.diff (Scene.mix F H s) X = 0 ↔ X ∈ D.rep '' C := by
    rintro s hs _ ⟨g,rfl⟩
    rw [crit s hs,D.inj.mem_set_image]
  refine D.lift_match hf hh (D.scene.isotopy sf sh (D.invariant hf fi) (D.invariant hh hi) lev hq ?_)
  rintro s hs _ ⟨g,rfl⟩ hg
  filter_upwards [hn s hs g ((crit s hs _).mp hg)] with X hx h
  exact (hq s hs _ ((D.scene.stay _ _).mpr (mem_range_self g))).mpr (hx h)

end MatrixData
end
end HeatKernel.ClassicalGroups.Matching
