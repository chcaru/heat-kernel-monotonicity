/-
An even test sum is fixed by the entire panel group once each generator fixes it.
-/
import PolarHeat.HexGeneratingWalls
import PolarHeat.FourLongReflections
import PolarHeat.FourInvariant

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

def fixed (s : (V → ℝ) → ℝ) : Subgroup (V ≃ₗᵢ[ℝ] V) where
  carrier := {T | ∀ g : V → ℝ, Function.Even g → s (g ∘ T) = s g}
  one_mem' := fun _ _ => rfl
  mul_mem' := by
    intro T U h k g hg
    exact (k (g ∘ T) (even_comp hg T)).trans (h g hg)
  inv_mem' := by
    intro T h g hg
    have he := h (g ∘ T.symm) (even_comp hg _)
    rw [show (g ∘ T.symm) ∘ T = g by funext x;simp] at he
    exact he.symm

theorem preserves {s : (V → ℝ) → ℝ}
    (ha : ∀ w ∈ panels b, ∀ g : V → ℝ, Function.Even g → s (g ∘ w.linear) = s g)
    (ht : T ∈ reflections b) (g : V → ℝ) (hg : Function.Even g) :
    s (g ∘ T) = s g := by
  have hf : reflections b ≤ fixed s := by
    apply (Subgroup.closure_le _).mpr
    rintro _ ⟨w,hw,rfl⟩
    exact ha w hw
  exact hf ht g hg
end
end PolarHeat.Enlarged
