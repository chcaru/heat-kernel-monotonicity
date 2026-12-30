/-
A signed root match preserves the coroot inclusion and the finite index of the requested lattice.
-/
import PolarHeat.MatchedAxes
import PolarHeat.PeriodCover

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : V ≃ₗᵢ[ℝ] W} {Λ : Submodule ℤ V} {L : Submodule ℤ W}
    {X : Type} [MetricSpace X]

variable {ι κ : Type} {Q : ι → Factor V} {P : κ → Factor W}
open Deck

def periodImage (A : V ≃ₗᵢ[ℝ] W) (Λ : Submodule ℤ V) : Submodule ℤ W :=
  Λ.comap (A.symm.toLinearEquiv.toLinearMap.restrictScalars ℤ)

lemma periodImage_mem (a : V) : A a ∈ periodImage A Λ ↔ a ∈ Λ := by
  change A.symm (A a) ∈ Λ ↔ _
  rw [A.symm_apply_apply]

variable {D : Submodule ℤ V} {τ : Type} {w : τ → V}

theorem Transversal.map (tr : Transversal Λ D w) (e : ∀ x, x ∈ Λ ↔ A x ∈ L) :
    Transversal L (periodImage A D) (A ∘ w) := by
  refine ⟨?_,fun i => (e _).mp (tr.periods i),?_,?_⟩
  · intro y
    obtain ⟨x,rfl⟩ := A.surjective y
    exact fun h => (e _).mp (tr.sub ((periodImage_mem _).mp h))
  · intro y hy
    obtain ⟨x,rfl⟩ := A.surjective y
    obtain ⟨i,hi⟩ := tr.complete _ ((e _).mpr hy)
    exact ⟨i,by rw [Function.comp_apply,← map_sub,periodImage_mem];exact hi⟩
  intro i j h
  apply tr.unique
  rwa [Function.comp_apply,Function.comp_apply,← map_sub,periodImage_mem] at h

theorem JacobiFrame.RootMatch.lower (r : RootMatch Q P A)
    (lo : corootSpan Q ≤ D) : corootSpan P ≤ periodImage A D := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j,rfl⟩
  obtain ⟨i,rfl⟩ := r.index.surjective j
  have he : A (corootOf (Q i).a) ∈ periodImage A D :=
    (periodImage_mem _).mpr (lo (Submodule.subset_span (Set.mem_range_self i)))
  rw [corootOf,map_smul,← A.norm_map (Q i).a] at he
  rcases r.sign i with hu|hu
  · rw [hu] at he
    exact he
  rw [hu,norm_neg,smul_neg,Submodule.neg_mem_iff] at he
  exact he
end
end PolarHeat
