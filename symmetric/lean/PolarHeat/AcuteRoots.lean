/-
Subtracting an acute pair and bounding the integral multiples of a root.
-/
import PolarHeat.CrystallographicRoots

open Finset
open scoped RealInnerProductSpace

namespace PolarHeat.Dynkin
noncomputable section

open PDE Harmonic
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V} {L : Submodule ℤ V}
    {x y z a b c q : V} {S : Set V}

namespace Arrangement
variable (h : Arrangement R)
include h

theorem first (ha : a ∈ roots R) (hb : b ∈ roots R) (hp : 0 < ⟪b,a⟫) :
    height a b = 1 ∨ 2 ≤ height a b := by
  obtain ⟨n,hn⟩ := h.integral a ha b hb
  have h1 : 0 < n := by exact_mod_cast hn ▸ (height_pos (h.ne ha)).mpr hp
  rw [hn]
  exact_mod_cast (show n = 1 ∨ 2 ≤ n by omega)

theorem difference (ha : a ∈ roots R) (hb : b ∈ roots R)
    (hn : a ≠ b) (hp : 0 < ⟪a,b⟫) : a-b ∈ roots R := by
  rcases h.first hb ha hp with ht|ht
  · simpa [reflect_eq,ht] using h.closed hb ha
  rcases h.first ha hb (by rwa [real_inner_comm]) with hu|hu
  · simpa [reflect_eq,hu] using neg (h.closed ha hb)
  rw [height_eq,le_div_iff₀ (pow_pos (norm_pos_iff.mpr (h.ne ha)) _),real_inner_comm a] at hu
  rw [height_eq,le_div_iff₀ (pow_pos (norm_pos_iff.mpr (h.ne hb)) _)] at ht
  have h0 := pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) 2
  rw [norm_sub_sq_real] at h0
  linarith

theorem multiple (ha : a ∈ roots R) (hn : n ≠ (0 : ℕ)) (hx : (n:ℝ) • a ∈ roots R) :
    n = 1 ∨ n = 2 := by
  obtain ⟨m,hm⟩ := h.integral _ hx a ha
  have ha' := norm_ne_zero_iff.mpr (h.ne ha)
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  rw [height_eq,norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg n),real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hm
  have he : 2 = (n:ℝ) * m := by
    rw [← hm]
    field_simp
  have hp : 0 < (m:ℝ) := pos_of_mul_pos_right (by rw [← he]; norm_num) (Nat.cast_nonneg n)
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from Int.add_one_le_of_lt
    (by exact_mod_cast hp))
  have hle : (n:ℝ) ≤ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have h2 : n ≤ 2 := by exact_mod_cast hle
  omega

end Arrangement

end
end PolarHeat.Dynkin
