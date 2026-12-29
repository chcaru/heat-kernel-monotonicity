/-
The lower terms are a sum of nonnegative multiples of the interior frequencies of the root string.
-/
import PolarHeat.WeightString

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}


def raw (a x v : V) := ⟪v,a⟫ * cot (π*⟪a,x⟫) * Real.sin (2*π*⟪v,x⟫)
def string (a v : V) (g : V → ℝ) := |⟪v,a⟫| * (g v + 2 * row a v g)
def atPoint (x u : V) := wave u x

variable {a : V}

lemma pair_positive (ha : a ≠ 0) (h : Real.sin (π*⟪a,x⟫) ≠ 0)
    {n : ℕ} (e : height a v = n+1) :
    raw a x v + raw a x (reflect a v) =
    string a v (atPoint x) + string a (reflect a v) (atPoint x) := by
  have hp : 0 < height a v := by rw [e]; positivity
  have hz : height a (reflect a v) ≤ 1 := by rw [reflect_height]; linarith
  have he : reflect a v = step a v n := by rw [reflect_eq,e,step]
  have hq := cot_sum (2*π*⟪v,x⟫) _ h n
  simp_rw [← inner_step] at hq
  have ht : row a v (atPoint x) = ∑ k ∈ range n, Real.cos (2*π*⟪step a v k,x⟫) := by
    rw [row,steps_of_height e];rfl
  rw [raw,raw,string,string,row_zero hz,ht,reflect_pair,abs_neg,
    abs_of_pos ((height_pos ha).mp hp),he]
  simp only [atPoint,wave]
  linarith only [congrArg (fun y => ⟪v,a⟫ * y) hq]

lemma pair_formula (ha : a ≠ 0) (h : Real.sin (π*⟪a,x⟫) ≠ 0)
    (e : ∃ z : ℤ, height a v = z) :
    raw a x v + raw a x (reflect a v) =
    string a v (atPoint x) + string a (reflect a v) (atPoint x) := by
  obtain ⟨z,hz⟩ := e
  rcases lt_trichotomy z 0 with hn|rfl|hp
  · have he : height a (reflect a v) = (Int.toNat (-z-1) : ℝ)+1 := by
      rw [reflect_height,hz,← Int.cast_neg,← Int.cast_one (R := ℝ),← Int.cast_natCast,← Int.cast_add]
      congr 1;omega
    have hh := pair_positive ha h he
    rw [reflect,Mirror.invol,add_comm (raw a x _),add_comm (string a _ _)] at hh
    exact hh
  · have hv : ⟪v,a⟫ = 0 := by
      rw [height_eq,Int.cast_zero,div_eq_zero_iff] at hz
      simpa [ha] using hz
    simp [raw,string,reflect_pair,hv]
  apply pair_positive (n := (z-1).toNat) ha h
  rw [hz,← Int.cast_one (R := ℝ),← Int.cast_natCast,← Int.cast_add]
  congr 1;omega
end
end PolarHeat.Harmonic
