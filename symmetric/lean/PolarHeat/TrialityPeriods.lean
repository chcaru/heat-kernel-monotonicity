/-
Both specified orthogonal reflections preserve the even-sum lattice exactly.
-/
import PolarHeat.TrialityMirrors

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

lemma reflected_even (h : ∀ i j, reflect A (e i) + reflect A (e j) ∈ even e) :
    ∀ x, x ∈ even e ↔ reflect A x ∈ even e := by
  have hh : even e ≤ (even e).comap ((reflect A).toLinearEquiv.toLinearMap.restrictScalars ℤ) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨i,j,rfl⟩
    change reflect A (e i+e j) ∈ even e
    rw [map_add]
    exact h _ _
  intro x
  refine ⟨fun hx => hh hx,fun hx => ?_⟩
  have he : reflect A (reflect A x) ∈ even e := hh hx
  rwa [show reflect A (reflect A x) = x from Mirror.invol _ _] at he

theorem triality_even (h : Chart r e) :
    (∀ x, x ∈ even e ↔ reflect (halfSum e) x ∈ even e) ∧
    (∀ x, x ∈ even e ↔ reflect (e 0) x ∈ even e) := by
  constructor
  · apply reflected_even
    intro i j
    rw [half_action h,half_action h]
    have he := h.twice_iff.mpr (by decide)
    convert! (even e).sub_mem (ClassicalType.sum_mem e i j) he using 1
    rw [two_smul];abel
  · apply reflected_even
    intro i j
    have he (i) : reflect (e 0) (e i) = e i ∨ reflect (e 0) (e i) = -e i := by
      by_cases hi : i = 0
      · exact .inr (by rw [hi,flips])
      exact .inl (fixes (h.hf.ortho _ _ (Ne.symm hi)))
    exact even_sign_aux (a := reflect (e 0) ∘ e) he
      (ClassicalType.sum_mem _ i j)
end
end PolarHeat.Enlarged
