/-
Coordinates of the reflected segment in the dual lattice.
-/
import PolarHeat.SineString
import PolarHeat.Image

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Harmonic
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE ContDiff

variable {x y v u w : V} {ι : Type} [Fintype ι] {R : ι → Factor V}
    {L : Submodule ℤ V} {r t : ℝ}


abbrev reflect (a : V) := (Mirror.mk a 0).linear
def height (a v : V) := ⟪v,corootOf a⟫
def step (a v : V) (k : ℕ) := v - ((k:ℝ)+1) • a
def steps (a v : V) := ⌊height a v⌋₊ - 1
def row (a v : V) (g : V → ℝ) := ∑ j ∈ range (steps a v), g (step a v j)

variable {a : V}

lemma height_eq (a v : V) : height a v = 2 * ⟪v,a⟫ / ‖a‖^2 := by
  rw [height,corootOf,real_inner_smul_right]; ring

lemma reflect_eq (a v : V) : reflect a v = v - height a v • a := by
  rw [reflect, Mirror.linear_eq,height_eq,real_inner_comm v a]

lemma reflect_pair (a v : V) : ⟪reflect a v,a⟫ = -⟪v,a⟫ := by
  by_cases h : a = 0
  · simp [h]
  have hn := norm_ne_zero_iff.mpr h
  rw [reflect_eq,inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq,height_eq]
  field_simp
  ring

lemma reflect_height (a v : V) : height a (reflect a v) = -height a v := by
  rw [height_eq,height_eq,reflect_pair];ring

lemma height_pos (h : a ≠ 0) : 0 < height a v ↔ 0 < ⟪v,a⟫ := by
  rw [height_eq,lt_div_iff₀ (pow_pos (norm_pos_iff.mpr h) 2)]
  constructor <;> intro h <;> linarith

lemma steps_of_height {n : ℕ} (h : height a v = n+1) : steps a v = n := by
  rw [steps,h,← Nat.cast_succ,Nat.floor_natCast,Nat.succ_sub_one]

lemma row_zero (h : height a v ≤ 1) (g : V → ℝ) : row a v g = 0 := by
  have he : steps a v = 0 :=
    Nat.sub_eq_zero_of_le (by simpa using Nat.floor_mono h)
  simp [row,he]

lemma inner_step (a v x : V) (k : ℕ) : 2*π*⟪step a v k,x⟫ =
    2*π*⟪v,x⟫ - 2*((k:ℝ)+1)*(π*⟪a,x⟫) := by
  rw [step,inner_sub_left,real_inner_smul_left];ring
end
end PolarHeat.Harmonic
