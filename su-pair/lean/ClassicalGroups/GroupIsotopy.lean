/-
Level matching on the group itself, including a jointly smooth isotopy and inverse.
-/
import ClassicalGroups.MatrixAtlas

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set


variable {G : Type} [Group G] [TopologicalSpace G]
  {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {L : Submodule ℝ A}

open FirstFoot.MetricHeat

/-- Joint smoothness on the group by ambient smooth extension at each parameter and point. -/
def SmoothFamily (ρ : G → A) (U : ℝ → G → G) : Prop :=
  ∃ u : ℝ × A → A, ∀ s ∈ Scene.segment, ∀ x, ContDiffAt ℝ ∞ u (s,ρ x) ∧ u (s,ρ x) = ρ (U s x)

/-- An equivariant isotopy from the identity rel the given set. At the endpoint the
two functions differ by a smooth increasing change of level. -/
def LevelMatch (ρ : G → A) (C : Set G) (f h : G → ℝ) : Prop :=
  ∃ (Φ : ℝ → G ≃ G) (ψ : ℝ ≃o ℝ), ContDiff ℝ ∞ ψ ∧ ContDiff ℝ ∞ ψ.symm ∧
    SmoothFamily ρ (fun s => Φ s) ∧ SmoothFamily ρ (fun s => (Φ s).symm) ∧
    (∀ x, Φ 0 x = x) ∧ (∀ s ∈ Scene.segment, ∀ x ∈ C, Φ s x = x) ∧
    (∀ s ∈ Scene.segment, ∀ g x, Φ s (g*x*g⁻¹) = g * Φ s x * g⁻¹) ∧
    (∀ x, h (Φ 1 x) = ψ (f x))

namespace MatrixData

variable (D : MatrixData G L) [IsTopologicalGroup G] [CompactSpace G]

omit [IsTopologicalGroup G] [CompactSpace G] [FiniteDimensional ℝ A] in
theorem lift_eq {x : A} (hx : x ∈ range D.rep) : D.rep (Function.invFun D.rep x) = x :=
  Function.invFun_eq hx

variable {C : Set A} {u v : ℝ × A → A}

theorem lift_pair (h : D.scene.Isotopic C u v) :
    ∃ Φ : ℝ → G ≃ G, ∀ s ∈ Scene.segment, ∀ x : G,
      D.rep (Φ s x) = u (s,D.rep x) ∧ D.rep ((Φ s).symm x) = v (s,D.rep x) := by
  classical
  have hu (s) (hs : s ∈ Scene.segment) (x : G) :=
    D.lift_eq (h.1.2 s hs _ (mem_range_self x)).2.1
  have hv (s) (hs : s ∈ Scene.segment) (x : G) :=
    D.lift_eq (h.2.1.2 s hs _ (mem_range_self x)).2.1
  have he (s) (hs : s ∈ Scene.segment) : ∃ e : G ≃ G, ∀ x : G,
      D.rep (e x) = u (s,D.rep x) ∧ D.rep (e.symm x) = v (s,D.rep x) := by
    refine ⟨⟨fun x => Function.invFun D.rep (u (s,D.rep x)),
      fun x => Function.invFun D.rep (v (s,D.rep x)),?_,?_⟩,fun x => ⟨hu s hs x,hv s hs x⟩⟩
    · intro x
      apply D.inj
      dsimp only
      rw [hv s hs,hu s hs]
      exact (h.2.2 s hs _ (mem_range_self x)).1
    · intro x
      apply D.inj
      dsimp only
      rw [hu s hs,hv s hs]
      exact (h.2.2 s hs _ (mem_range_self x)).2
  refine ⟨fun s => if hs : s ∈ Scene.segment then (he s hs).choose else Equiv.refl _,?_⟩
  intro s hs
  simpa only [dif_pos hs] using (he s hs).choose_spec

end MatrixData
end
end HeatKernel.ClassicalGroups.Matching
