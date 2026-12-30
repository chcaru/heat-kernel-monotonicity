/-
Exhaustive comparison for all integral weights at and below the second C4 level.
-/
import PolarHeat.RankFourWeights

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {f : Fin (3+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (3+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Harmonic

namespace Full

variable (h : Dispersion r 0 l m f R)
include h

lemma second_candidates (hl : 0 < l) (hx : integerOn (half f) x) (hn : x ≠ 0)
    (hb : energy R x ≤ ClassicalType.doubled 3 r 0 l m) :
    (energy R x = mixedCost 3 r 0 l m ∧ Middle f x) ∨
    (energy R x = ClassicalType.doubled 3 r 0 l m ∧ Doubled f x) := by
  by_cases hc : ∀ i, magnitude f x i < 2
  · rcases small_four h.toChart hx hn hc with hm|hm
    · exact .inl ⟨(h.mid_bound hx hn).2.mpr hm,hm⟩
    rw [doubled,le_div_iff₀ h.positive,mul_comm,h.formula,hm,price_four,price_dbl] at hb
    linarith
  push Not at hc
  obtain ⟨i,hi⟩ := hc
  have hu := h.sharp (fun j => by simp [twice,unit];split <;> norm_num) (double_lower hi)
  rw [price_twice] at hu
  have he := hb.antisymm hu.1
  exact .inr ⟨he,i,hu.2 he⟩

lemma second_witness (i) :
    integerOn (half f) (dbl r f i) ∧ dbl r f i ≠ 0 ∧
      energy R (dbl r f i) = ClassicalType.doubled 3 r 0 l m := by
  refine ⟨by simpa [plus,dbl,two_smul] using h.plus_mem i i,?_,?_⟩
  · intro hz
    have he := h.dbl_value i i
    simp [hz,twice,unit] at he
  rw [doubled,eq_div_iff h.positive.ne',mul_comm,h.formula,h.mag_dbl,price_twice]

end Full

end
end PolarHeat.ClassicalType
