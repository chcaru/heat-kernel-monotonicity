/-
The common finite partition of the critical set along a linear deformation.
-/
import ClassicalGroups.NearbyLevels

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.ClassicalGroups.Matching
noncomputable section

open Set

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
namespace Scene

variable (S : Scene G E V) {f : E → ℝ}

def mix (f h : E → ℝ) (s : ℝ) (x : E) := (1-s) * f x + s * h x

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] theorem mix_zero (f h : E → ℝ) : mix f h 0 = f := by funext; simp [mix]
omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp] theorem mix_one (f h : E → ℝ) : mix f h 1 = h := by funext; simp [mix]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem mix_shift (f h : E → ℝ) (s t : ℝ) :
    shift (mix f h s) (h-f) (t-s) = mix f h t := by
  funext x
  simp only [shift,mix,Pi.sub_apply]
  ring

def Levels (C : Set E) (f h : E → ℝ) : Prop :=
  ∀ s ∈ segment, (mix f h s '' (S.K ∩ C)).Finite ∧
  ∀ x ∈ S.K ∩ C, ∀ y ∈ S.K ∩ C, mix f h s x = mix f h s y →
    (h-f) x = (h-f) y

omit [IsTopologicalGroup G] in
theorem ranked {X : Type} (m : ℕ) (c : X → ℕ) (a : X → E) {C : Set E} {h : E → ℝ}
    (hc : ∀ x, c x ≤ m) (ha : S.K ∩ C ⊆ range a)
    (he : ∀ s ∈ segment, ∀ x y, mix f h s (a x) = mix f h s (a y) ↔ c x = c y) :
    S.Levels C f h := by
  intro s hs
  constructor
  · obtain ⟨e,he'⟩ := (Function.factorsThrough_iff (f := c) (mix f h s ∘ a)).mp
      fun x y hxy => (he s hs x y).mpr hxy
    refine ((Set.finite_Iic m).image e).subset ?_
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,rfl⟩ := ha hx
    exact ⟨c y,hc y,(congrFun he' y).symm⟩
  · intro x hx y hy
    obtain ⟨u,rfl⟩ := ha hx
    obtain ⟨v,rfl⟩ := ha hy
    intro hxy
    have ec := (he s hs u v).mp hxy
    have h1 := (he 1 ⟨zero_le_one,le_rfl⟩ u v).mpr ec
    have h0 := (he 0 ⟨le_rfl,zero_le_one⟩ u v).mpr ec
    rw [mix_one] at h1
    rw [mix_zero] at h0
    simp [h1,h0]

end Scene
end
end HeatKernel.ClassicalGroups.Matching
