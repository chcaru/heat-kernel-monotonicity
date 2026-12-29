/-
The three affine E obstructions as positive combinations of simple periods with zero squared norm.
-/
import PolarHeat.PeriodFork

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ADE
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {S : Set V} {x y z v w q : V} {L : Submodule ℤ V}
    {i j k n : ℕ} {p : ℕ → V}


namespace Chain

variable (c : Chain S r p n) (b : Base S L r q)
include c b

lemma short_arm (hx : x ∈ S) (a : Hook p n k x r) (h : k+1+k ≤ n) : k ≤ 2 := by
  by_contra! hk
  obtain ⟨hp,hs,he⟩ := c.three b a (j := k+1) (by omega) (by omega) (by omega)
  let u := p (k+4) - p 3
  have hu : 0 < ⟪u,q⟫ := by
    unfold u
    rw [inner_sub_left,sub_pos]
    exact c.increasing b (by omega) (by omega)
  have ho : ⟪tripleSum p (k+1),u⟫ = 0 := by
    simp only [tripleSum,u,inner_add_left]
    repeat rw [c.separate (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)]
    ring
  have hh : 0 < ⟪(2:ℝ) • x + (tripleSum p (k+1)+u),q⟫ := by
    simp only [inner_add_left,real_inner_smul_left]
    linarith [b.positive _ hx]
  have h₁ := positive_sq hh
  rw [norm_add_sq_real,norm_add_sq_real,norm_smul,mul_pow,Real.norm_of_nonneg (by norm_num),
    (b.roots hx).2,real_inner_smul_left,inner_add_right,he,ho,hs] at h₁
  unfold u at h₁
  rw [a.drop _ (by omega) _ (by omega) (by omega),c.side _ (by omega) _ (by omega) (by omega)] at h₁
  linarith

lemma long_arm (hx : x ∈ S) (a : Hook p n 2 x r) : n ≤ 7 := by
  by_contra! hn
  obtain ⟨hp,hs,he⟩ := c.three b a (j := 3) le_rfl (by decide) (by omega)
  obtain ⟨hp',hs',he'⟩ := c.three b a (j := 6) le_rfl (by decide) (by omega)
  have ho : ⟪tripleSum p 3,tripleSum p 6⟫ = 3*r := by
    simp only [tripleSum,inner_add_left,inner_add_right]
    have cross (j i u : ℕ) (hj : 3 ≤ j) (hj' : j ≤ 5) (hi : i ≤ 2) (hu : 6 ≤ u) (hu' : u ≤ 8) :
        ⟪p j-p i,p u-p i⟫ = r := by
      have d := quad (p := p) (n := n) (a := j) (b := i) (d := u) (e := i)
        (by omega) (by omega) (by omega) (by omega)
      rw [sub_self,norm_zero] at d
      repeat rw [c.side _ (by omega) _ (by omega) (by omega)] at d
      linarith
    repeat rw [cross _ _ _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    repeat rw [c.separate (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)]
    ring
  have hh : 0 < ⟪(3:ℝ) • x + (tripleSum p 3 + tripleSum p 6),q⟫ := by
    simp only [inner_add_left,real_inner_smul_left]
    linarith [b.positive _ hx]
  have h₁ := positive_sq hh
  rw [norm_add_sq_real,norm_add_sq_real,norm_smul,mul_pow,Real.norm_of_nonneg (by norm_num),
    (b.roots hx).2,real_inner_smul_left,inner_add_right,he,he',ho,hs,hs'] at h₁
  linarith

lemma no_second (m : Longest S r n) (hx : x ∈ S) (a : Hook p n 2 x r)
    (hn : 5 ≤ n) (hy : y ∈ S) (ho : y ∉ nodes p n) (hne : y ≠ x) :
    ⟪y,x⟫ = 0 := by
  refine (b.obtuse _ hy _ hx hne).resolve_left ?_
  intro h
  obtain ⟨hp,hs,he⟩ := c.three b a (j := 3) le_rfl (by decide) hn
  have ht : ⟪y,tripleSum p 3⟫ = 0 := by
    simp only [tripleSum,inner_add_right]
    repeat rw [c.silent b m hx a hy ho hne (by omega) (by omega)]
    ring
  have hh : 0 < ⟪y+((2:ℝ) • x + tripleSum p 3),q⟫ := by
    simp only [inner_add_left,real_inner_smul_left]
    linarith [b.positive _ hx,b.positive _ hy]
  have h₁ := positive_sq hh
  rw [norm_add_sq_real,norm_add_sq_real,norm_smul,mul_pow,Real.norm_of_nonneg (by norm_num),
    (b.roots hx).2,(b.roots hy).2,real_inner_smul_left,inner_add_right,real_inner_smul_right,
    he,h,ht,hs] at h₁
  linarith

end Chain
end
end PolarHeat.ADE
