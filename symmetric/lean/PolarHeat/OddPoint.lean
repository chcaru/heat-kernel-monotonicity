/-
Cell bounds for an odd unit point and a corner of the integral grid.
-/
import PolarHeat.RankTwo
import PolarHeat.FootRise

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {f : Fin (n+1) → V} {r m s l : ℝ} {x y z : V}
    {i j k : Fin (n+1)} {L H Q : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


namespace Chart
variable (h : Chart r f)
include h

lemma not_even (i) : f i ∉ even f := by
  let a := (1/2:ℝ) • ∑ j,rescale r (f j)
  have he (i) : ⟪a,f i⟫ = 1/2 := by
    simp [a,real_inner_smul_left,sum_inner,h.dual]
  intro hi
  have hh (z : V) (hz : ∃ j k,z = f j + f k) : ∃ t : ℤ, ⟪a,z⟫ = t := by
    obtain ⟨j,k,rfl⟩ := hz
    exact ⟨1,by rw [inner_add_right,he,he]; norm_num⟩
  obtain ⟨t,ht⟩ := TypeA.integral_span hh hi
  rw [he] at ht
  have hl : (0:ℝ) < t := by linarith
  have hu : (t:ℝ) < 1 := by linarith
  have hl' : 0 < t := by exact_mod_cast hl
  have hu' : t < 1 := by exact_mod_cast hu
  omega

lemma minimum (hz : z ∈ cube f) (hn : z ≠ 0) : r ≤ ‖z‖^2 := by
  have hu (u : V) (hu : u ∈ Set.range f) (v) (hv : v ∈ Set.range f) : Multiple r ⟪u,v⟫ := by
    obtain ⟨i,rfl⟩ := hu
    obtain ⟨j,rfl⟩ := hv
    refine ⟨if i = j then 1 else 0,?_⟩
    rw [h.value,h.kronecker]
    split <;> simp
  obtain ⟨a,ha⟩ := integral_pair hu hz hz
  rw [real_inner_self_eq_norm_sq] at ha
  have hp : (0:ℝ) < a :=
    pos_of_mul_pos_left (ha ▸ pow_pos (norm_pos_iff.mpr hn) 2) h.positive.le
  have ha' : 0 < a := by exact_mod_cast hp
  have ha'' : (1:ℝ) ≤ a := by exact_mod_cast Int.add_one_le_of_lt ha'
  exact ha.symm ▸ le_mul_of_one_le_left h.positive.le ha''

lemma odd_cell (i) : InCell (even f) (f i) := by
  refine ⟨(even f).zero_mem,fun z hz => ?_⟩
  rw [sub_zero,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),h.size]
  exact h.minimum ((cube f).sub_mem (unit_mem f i) (even_le f hz))
    (sub_ne_zero.mpr fun e => h.not_even i (e.symm ▸ hz))

lemma corner_cell (hx : ∀ i, |entry r f x i| ≤ 1/2) : InCell (even f) x := by
  rw [cell_iff]
  intro z hz
  rw [h.pairing,h.squares,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ h.positive.le
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  obtain ⟨k,hk⟩ := h.cube_entry (even_le f hz) i
  rw [hk]
  obtain ⟨hl,hu⟩ := abs_le.mp (hx i)
  rcases lt_trichotomy k 0 with he|he|he
  · have ht : (k:ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt he
    nlinarith
  · simp [he]
  have ht : (1:ℝ) ≤ k := by exact_mod_cast Int.add_one_le_of_lt he
  nlinarith
end Chart
end
end PolarHeat.ClassicalType
