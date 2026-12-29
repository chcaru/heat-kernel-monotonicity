/-
Classify the nearest lifts at the three-sheet contact without a choice of lattice basis.
-/
import PolarHeat.WeightTriangle

open Finset Real Filter
open scoped Topology

namespace PolarHeat.TypeA
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {e : Fin n → V} {r m : ℝ} {x y z : V}
    {i j k : Fin n} {s : Finset (Fin n)} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


namespace Frame
variable (h : Frame r e)
include h

lemma in_triple (hij : i ≠ j) (hp : 0 < s.card) (hn : s.card < n)
    (hz : ‖vertex e s‖^2 ≤ 2 * ⟪triangle e i j,vertex e s⟫) :
    s = {i} ∨ s = {i,j} := by
  rw [h.norm,h.triangle_pair] at hz
  have hu := le_of_mul_le_mul_left hz h.pos
  rw [mul_div_assoc] at hu
  clear hz
  obtain ⟨ha,hb⟩ := h.reciprocals
  by_cases h₁ : s.card = 1
  · left
    have hi : i ∈ s := by
      by_contra he
      rw [if_neg he,h₁,Nat.cast_one] at hu
      split_ifs at hu <;> linarith only [hu,ha,hb]
    exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr hi) (by simp [h₁])).symm
  have ht : (s.card:ℝ) < n := by exact_mod_cast hn
  have hc : 0 < 1 - (s.card:ℝ) / n := sub_pos.mpr ((div_lt_one h.size).mpr ht)
  have hd : (2:ℝ) ≤ s.card := by exact_mod_cast (show 2 ≤ s.card by omega)
  have hf := mul_le_mul_of_nonneg_right hd hc.le
  have he : i ∈ s ∧ j ∈ s ∧ s.card = 2 := by
    have hu' : (1+1/(n:ℝ)) * (if i ∈ s then 1 else (0:ℝ)) +
        (1-1/(n:ℝ)) * (if j ∈ s then 1 else 0) ≤ 2 := by split_ifs <;> linarith
    have hv : (s.card:ℝ) ≤ 2 := by
      apply le_of_mul_le_mul_right _ hc
      linarith only [hu,hu']
    have h2 : s.card ≤ 2 := by exact_mod_cast hv
    refine ⟨?_,?_,by omega⟩ <;> by_contra he <;> rw [if_neg he] at hu <;>
      split_ifs at hu <;> linarith only [hu,hf,ha,hb]
  right
  exact (eq_of_subset_of_card_le (insert_subset he.1 (singleton_subset_iff.mpr he.2.1) : ({i,j} : Finset _) ⊆ s)
    (by simp [he.2.2,hij])).symm

lemma weight_nearest (hij : i ≠ j)
    (hz : Nearest (weights e) (triangle e i j) z) : z = 0 ∨ z = e i ∨ z = e i + e j := by
  by_cases h₀ : z = 0
  · exact .inl h₀
  have hQ : coroots e ≤ weights e := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k,l,rfl⟩
    exact (weights e).sub_mem (weight e k) (weight e l)
  obtain ⟨s,hp,hn,rfl⟩ := h.small_shift hQ le_rfl (h.triangle_width hij) hz h₀
  have hb := pow_le_pow_left₀ (norm_nonneg _) (hz.2 0 (weights e).zero_mem) 2
  rw [sub_zero,norm_sub_sq_real] at hb
  rcases h.in_triple hij hp hn (by linarith) with rfl|rfl <;> simp [vertex,hij]

end Frame
end
end PolarHeat.TypeA
