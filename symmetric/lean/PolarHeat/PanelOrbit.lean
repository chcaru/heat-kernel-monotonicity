/-
A single element of the finite group folds every point of the nearest cell into the closed simplex.
-/
import PolarHeat.PanelReflections

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

open Harmonic
variable {ι : Type} [Fintype ι] {R : ι → Factor V} {n : ι → ℕ}
    {m : ℕ} {b : Fin (m+1) → V} {F : Set (Mirror V)} {T U : V ≃ₗᵢ[ℝ] V}

variable [FiniteDimensional ℝ V] [DiscreteTopology L] [IsZLattice ℝ L]

theorem fold (p : PanelTests b L R) (h : Simple R) (hn : Natural R n) (hx : InCell L x) :
    ∃ T ∈ reflections b, T x ∈ region (panels b) := by
  obtain ⟨c,hc⟩ := p.frame.panels_interior (half_pos (p.frame.pos 0)) (by ring)
  haveI := finite_reflections p h hn
  let A : reflections b → V := fun g => g.val x
  obtain ⟨_,⟨g,rfl⟩,hm⟩ := (Set.finite_range A).isCompact.exists_isMaxOn
    (Set.range_nonempty _) (f := fun y => ⟪y,c⟫) (continuous_id.inner continuous_const).continuousOn
  have he : Extra R L n g.val := generated p h hn g.property
  have ha : InCell L (A g) := by
    rw [cell_dist]
    exact (he.length x).trans ((cell_dist.mp hx).trans (g.val.norm_map x).symm)
  refine ⟨g.val,g.property,fun w hw => ?_⟩
  by_contra hf
  have hk : w.k = 0 := by_contra fun e => hf ((p.allowed w hw).outer ha e)
  have hu : w.linear ∈ reflections b := Subgroup.subset_closure ⟨w,hw,rfl⟩
  have hy : w.flip (A g) ∈ Set.range A := by
    rw [Mirror.flip,hk,zero_smul,add_zero]
    exact ⟨(⟨w.linear,hu⟩ : reflections b) * g,rfl⟩
  have hp : 0 < ⟪w.n,c⟫ := by simpa [Mirror.cut,hk] using hc w hw
  exact (w.flip_advance (A g) hp hf).not_ge (hm hy)
end
end PolarHeat.Enlarged
