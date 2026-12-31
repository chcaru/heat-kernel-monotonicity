/-
The vector extension and the two half-integral extensions are isometric by root-preserving reflections.
-/
import PolarHeat.MirrorCoset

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

def companion (e : Fin 4 → V) := even e ⊔ Submodule.span ℤ {halfSum e - e 0}

lemma signed_sum (h : Chart r e) : reflect (e 0) (halfSum e) = halfSum e - e 0 := by
  rw [halfSum,Fin.sum_univ_four,map_smul,map_add,map_add,map_add,flips,
    fixes h.quad.uv,fixes h.quad.uw,fixes h.quad.uz]
  module

theorem triality (h : Chart r e) :
    let T := reflect (halfSum e)
    let U := reflect (e 0)
    let d := rescale r ∘ e
    let F := Four.short (d 0) (d 1) (d 2) (d 3)
    (∀ g : V → ℝ, Function.Even g → F (g ∘ T) = F g ∧ F (g ∘ U) = F g) ∧
    (∀ x, x ∈ even e ↔ T x ∈ even e) ∧ (∀ x, x ∈ even e ↔ U x ∈ even e) ∧
    (∀ x, x ∈ cube e ↔ T x ∈ companion e) ∧
    (∀ x, x ∈ extension e ↔ U x ∈ companion e) := by
  intro T U d F
  obtain ⟨ha,hb⟩ := triality_even h
  obtain ⟨hu,ht⟩ := mirror_sign h
  have he := (four_group h.quad).2.2
  refine ⟨fun g hg => ⟨(he _ ht g hg).1,(he _ hu g hg).1⟩,ha,hb,?_,?_⟩
  · rw [cube_eq e 0]
    exact reflect_over ha (.inr (by rw [half_action h,neg_sub]))
  exact reflect_over hb (.inl (signed_sum h))
end
end PolarHeat.Enlarged
