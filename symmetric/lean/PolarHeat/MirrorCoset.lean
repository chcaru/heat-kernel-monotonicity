/-
A reflection preserves a base lattice and carries its extra generator to the prescribed class.
-/
import PolarHeat.TrialityPeriods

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

variable {D : Subgroup (V ≃ₗᵢ[ℝ] V)} {w : Mirror V} {A B C Z : V}

open Four ClassicalType

variable {e : Fin 4 → V}

lemma reflect_over (ha : ∀ x, x ∈ L ↔ reflect A x ∈ L)
    (he : reflect A B = C ∨ reflect A B = -C) :
    ∀ x, x ∈ L ⊔ Submodule.span ℤ {B} ↔ reflect A x ∈ L ⊔ Submodule.span ℤ {C} := by
  have aux (u v : V) (h : reflect A u = v ∨ reflect A u = -v) (x : V)
      (hx : x ∈ L ⊔ Submodule.span ℤ {u}) : reflect A x ∈ L ⊔ Submodule.span ℤ {v} := by
    obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨n,rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [map_add,map_zsmul]
    refine Submodule.add_mem _ (Submodule.mem_sup_left ((ha _).mp hy))
      (Submodule.mem_sup_right (Submodule.smul_mem _ _ ?_))
    have hv : v ∈ Submodule.span ℤ {v} := Submodule.subset_span rfl
    rcases h with h|h
    · rwa [h]
    rw [h]
    exact Submodule.neg_mem _ hv
  have h' : reflect A C = B ∨ reflect A C = -B := by
    have hb : reflect A (reflect A B) = B := Mirror.invol _ _
    rcases he with h|h
    · left; rwa [h] at hb
    right
    rw [h,map_neg] at hb
    exact neg_eq_iff_eq_neg.mp hb
  refine fun x => ⟨aux _ _ he x,fun h => ?_⟩
  simpa only [show reflect A (reflect A x) = x from Mirror.invol _ _] using aux _ _ h' _ h
end
end PolarHeat.Enlarged
