/-
The coweights of the short system are precisely the integral and simultaneous half-integral vectors.
-/
import PolarHeat.FourCorootTest

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Enlarged
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y z u v : V} {r : ℝ} {S L : Submodule ℤ V}

open Four ClassicalType
variable {b : Fin 4 → V} {a : Fin 4 → V} {P : V → Prop}

def pairedWith (r : ℝ) (L : Submodule ℤ V) : Submodule ℤ V where
  carrier := {z | integerOn L (rescale r z)}
  zero_mem' := by simpa [rescale] using (test_upper L).zero
  add_mem' := by
    intro a b ha hb x hx
    obtain ⟨k,hk⟩ := ha _ hx
    obtain ⟨l,hl⟩ := hb _ hx
    exact ⟨k+l,by simp [Int.cast_add,← hk,← hl,rescale,smul_add,inner_add_left]⟩
  smul_mem' := by
    intro k a ha x hx
    obtain ⟨l,hl⟩ := ha _ hx
    refine ⟨k*l,?_⟩
    rw [Int.cast_mul,← hl,rescale,rescale,smul_comm,← Int.cast_smul_eq_zsmul ℝ,real_inner_smul_left]

lemma reciprocal (r : ℝ) : even b ≤ pairedWith r L ↔ ∀ x ∈ L, integerOn (even b) (rescale r x) := by
  have he (x y : V) : ⟪rescale r x,y⟫ = ⟪rescale r y,x⟫ := by
    rw [rescale,rescale,real_inner_smul_left,real_inner_smul_left,real_inner_comm]
  constructor <;> intro h x hx y hy
  · exact (he x y) ▸ (h hy x hx)
  · rw [he]
    exact h y hy x hx

theorem four_short_upper (h : Chart r b) :
    shortTest (rescale r ∘ b) (integerOn L) ↔ L ≤ half b := by
  rw [short_iff (test_upper _)]
  have he : even b ≤ pairedWith r L ↔ L ≤ half b := by
    rw [reciprocal]
    simp only [h.exact_dual,rescale,smul_inv_smul₀ h.positive.ne']
    rfl
  rw [← he,even_le_iff]
  have hm (x : V) : x ∈ pairedWith r L ↔ integerOn L (rescale r x) := Iff.rfl
  simp only [Function.comp_apply,hm,rescale,smul_add,smul_sub]
end
end PolarHeat.Enlarged
