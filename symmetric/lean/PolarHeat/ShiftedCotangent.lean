/-
The reflected cotangent identity with arbitrary phase. Both sine and cosine probes are included.
-/
import PolarHeat.ShiftedWaves

open Filter Real Finset
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat.Harmonic
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z u v a b q : V} {e t : ℝ}

def shifted (θ : ℝ) (x u : V) := tone θ u x

def force (θ : ℝ) (a x v : V) :=
  ⟪v,a⟫ * Real.cot (π*⟪a,x⟫) * Real.sin (2*π*⟪v,x⟫-θ)

lemma phase_step (θ : ℝ) (a v x : V) (k : ℕ) : 2*π*⟪step a v k,x⟫ - θ =
    2*π*⟪v,x⟫ - θ - 2*((k:ℝ)+1)*(π*⟪a,x⟫) := by
  rw [inner_step];ring

variable (θ : ℝ)

lemma shift_positive (ha : a ≠ 0) (h : Real.sin (π*⟪a,x⟫) ≠ 0)
    {n : ℕ} (e : height a v = n+1) :
    force θ a x v + force θ a x (reflect a v) =
    string a v (shifted θ x) + string a (reflect a v) (shifted θ x) := by
  have hp : 0 < height a v := by rw [e]; positivity
  have hz : height a (reflect a v) ≤ 1 := by rw [reflect_height]; linarith
  have he : reflect a v = step a v n := by rw [reflect_eq,e,step]
  have hq := cot_sum (2*π*⟪v,x⟫ - θ) _ h n
  simp_rw [← phase_step] at hq
  have ht : row a v (shifted θ x) = ∑ k ∈ range n, Real.cos (2*π*⟪step a v k,x⟫-θ) := by
    rw [row,steps_of_height e];rfl
  rw [force,force,string,string,row_zero hz,ht,reflect_pair,abs_neg,
    abs_of_pos ((height_pos ha).mp hp),he]
  simp only [shifted,tone]
  linarith only [congrArg (fun y => ⟪v,a⟫ * y) hq]

lemma shift_pair (ha : a ≠ 0) (h : Real.sin (π*⟪a,x⟫) ≠ 0)
    (e : ∃ z : ℤ, height a v = z) :
    force θ a x v + force θ a x (reflect a v) =
    string a v (shifted θ x) + string a (reflect a v) (shifted θ x) := by
  obtain ⟨z,hz⟩ := e
  rcases lt_trichotomy z 0 with hn|rfl|hp
  · have he : height a (reflect a v) = (Int.toNat (-z-1) : ℝ)+1 := by
      rw [reflect_height,hz,← Int.cast_neg,← Int.cast_one (R := ℝ),← Int.cast_natCast,← Int.cast_add]
      congr 1;omega
    have hh := shift_positive θ ha h he
    rw [reflect,Mirror.invol,add_comm (force θ a x _),add_comm (string a _ _)] at hh
    exact hh
  · have hv : ⟪v,a⟫ = 0 := by
      rw [height_eq,Int.cast_zero,div_eq_zero_iff] at hz
      simpa [ha] using hz
    simp [force,string,reflect_pair,hv]
  apply shift_positive θ (n := (z-1).toNat) ha h
  rw [hz,← Int.cast_one (R := ℝ),← Int.cast_natCast,← Int.cast_add]
  congr 1;omega
end
end PolarHeat.Harmonic
