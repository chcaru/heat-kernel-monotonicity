/-
Extend a commuting family of lifts to a single Cartan subspace.
-/
import PolarHeat.EuclideanCommutation


open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

open Metric Set Riemann
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {q : M.Orbit X} {f : W → X} {u v : W} {r t : ℝ} {d : q.Normal}

lemma commute_span {S : Set T} {a : T} (h : ∀ x ∈ S, Commute (M.P a) (M.P x)) :
    ∀ y ∈ Submodule.span ℝ S, Commute (M.P a) (M.P y) := by
  intro y hy
  induction hy using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => rw [map_zero];exact Commute.zero_right _
  | add x y _ _ hx hy => rw [map_add];exact hx.add_right hy
  | smul c x _ hx => rw [map_smul];exact hx.smul_right c

theorem commute_extend [FiniteDimensional ℝ T] {S : Set T}
    (h : ∀ a ∈ S, ∀ b ∈ S, Commute (M.P a) (M.P b)) :
    ∃ F : Submodule ℝ T, M.Flat F ∧ S ⊆ F := by
  have ha : M.Abelian (Submodule.span ℝ S) := by
    intro x hx y hy
    exact commute_span (fun z hz => (commute_span (h z hz) x hx).symm) _ hy
  obtain ⟨F,he,hf⟩ := M.extend ha
  exact ⟨F,hf,fun _ hz => he (Submodule.subset_span hz)⟩

namespace Plane
variable (p : Plane d f r)
include p

theorem common [FiniteDimensional ℝ T] [CompactSpace X] :
    ∃ F : Submodule ℝ T, M.Flat F ∧ ∀ u ∈ ball 0 r, lift d f u ∈ F := by
  obtain ⟨F,hf,hs⟩ := commute_extend (M := M) (S := lift d f '' ball 0 r)
    (by rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩;exact p.commuting hu hv)
  exact ⟨F,hf,fun u hu => hs (mem_image_of_mem _ hu)⟩
end Plane
end Orbit
end SymmetricPair
end
end PolarHeat
