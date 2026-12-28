/-
Pass the level equivalence from a matrix embedding to the actual group.
-/
import ClassicalGroups.GroupIsotopy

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

theorem rep_conj (g x : G) :
    D.rep (g * x * g⁻¹) = D.scene.a.act g (D.rep x) := by
  rw [D.mul,D.mul]
  rfl

theorem invariant {f : G → ℝ} {F : A → ℝ} (hf : ∀ x, F (D.rep x) = f x)
    (h : ∀ g x, f (g*x*g⁻¹) = f x) : D.scene.Inv F := by
  rintro g _ ⟨x,rfl⟩
  rw [← D.rep_conj,hf,hf,h]

theorem lift_match {C : Set G} {f h : G → ℝ} {F H : A → ℝ}
    (hf : ∀ x, F (D.rep x) = f x) (hh : ∀ x, H (D.rep x) = h x)
    (he : D.scene.Equivalent (D.rep '' C) F H) : LevelMatch D.rep C f h := by
  obtain ⟨u,v,p,hI,hp,hp',he⟩ := he
  obtain ⟨Φ,hΦ⟩ := D.lift_pair hI
  have h0 : (0:ℝ) ∈ Scene.segment := ⟨le_rfl,zero_le_one⟩
  have h1 : (1:ℝ) ∈ Scene.segment := ⟨zero_le_one,le_rfl⟩
  refine ⟨Φ,p,hp,hp',⟨u,fun s hs x => ⟨(hI.1.2 s hs _ (mem_range_self x)).1,
    (hΦ s hs x).1.symm⟩⟩,⟨v,fun s hs x => ⟨(hI.2.1.2 s hs _ (mem_range_self x)).1,
    (hΦ s hs x).2.symm⟩⟩,?_,?_,?_,?_⟩
  · exact fun x => D.inj ((hΦ 0 h0 x).1.trans (hI.1.1 _ (mem_range_self x)))
  · exact fun s hs x hx => D.inj ((hΦ s hs x).1.trans
      ((hI.1.2 s hs _ (mem_range_self x)).2.2.1 (mem_image_of_mem _ hx)))
  · intro s hs g x
    apply D.inj
    rw [(hΦ s hs _).1,D.rep_conj,D.rep_conj,(hΦ s hs _).1]
    exact (hI.1.2 s hs _ (mem_range_self x)).2.2.2 g
  intro x
  rw [← hh,← hf,(hΦ 1 h1 _).1]
  exact he _ (mem_range_self x)

end MatrixData
end
end HeatKernel.ClassicalGroups.Matching
