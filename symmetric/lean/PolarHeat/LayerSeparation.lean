/-
The cross term is at least 1/n by separation of integral coordinates.
-/
import PolarHeat.FundamentalLayer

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

variable {a b d k' : ℕ} {l : ℤ}

open Harmonic Spacing

lemma Above.strict (hs : Above e s y) (hp : 0 < s.card) (hn : s.card < n)
    (h : Frame r e) (hy : y ≠ 0) :
    ∃ i ∈ s, ∃ j ∈ sᶜ, projection e y j < projection e y i := by
  by_contra! he
  have ht (i) (hi : i ∈ s) (j) (hj : j ∉ s) : projection e y i = projection e y j :=
    le_antisymm (he i hi j (mem_compl.mpr hj)) (hs i hi j hj)
  obtain ⟨i,hi⟩ := card_pos.mp hp
  obtain ⟨j,hj⟩ := card_pos.mp (show 0 < sᶜ.card by
    rw [card_compl,Fintype.card_fin]; omega)
  have ha (l) : projection e y l = projection e y i := by
    by_cases hl : l ∈ s
    · exact (ht l hl j (mem_compl.mp hj)).trans (ht i hi j (mem_compl.mp hj)).symm
    exact (ht i hi _ hl).symm
  obtain ⟨k,l,hkl⟩ := h.spread hy
  exact hkl ((ha _).trans (ha _).symm)

lemma separations (h : Frame r e) (s : Finset (Fin n)) (y : V) :
    (∑ i ∈ s, ∑ j ∈ sᶜ, (projection e y i - projection e y j)) =
    n * (r * ⟪omega r e s,y⟫) := by
  simp only [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,h.omega_dot]
  have hc := sum_add_sum_compl s (projection e y)
  rw [h.centered] at hc
  have hh : (sᶜ.card:ℝ) + s.card = n := by
    exact_mod_cast (show sᶜ.card + s.card = n by simp)
  rw [eq_neg_of_add_eq_zero_right hc,← hh]
  ring

lemma Above.cross (hs : Above e s y) (hp : 0 < s.card) (hn : s.card < n)
    (h : Frame r e) (ht : integerOn (coroots e) y) (hy : y ≠ 0) :
    1/(n:ℝ) ≤ r * ⟪omega r e s,y⟫ := by
  obtain ⟨i,hi,j,hj,he⟩ := hs.strict hp hn h hy
  rw [div_le_iff₀ h.size,mul_comm,← separations h]
  have h₀ (i) (hi : i ∈ s) (j) (hj : j ∈ sᶜ) : 0 ≤ projection e y i - projection e y j :=
    sub_nonneg.mpr (hs i hi j (mem_compl.mp hj))
  exact (le_sub_iff_add_le'.mpr (step_gap ht he)).trans
    ((single_le_sum (h₀ i hi) hj).trans (single_le_sum (fun l hl => sum_nonneg (h₀ l hl)) hi))

end
end PolarHeat.TypeA
