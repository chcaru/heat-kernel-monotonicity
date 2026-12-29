/-
A four-arm obstruction rules out two attachments even at different path vertices.
-/
import PolarHeat.PeriodAttachment

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ADE
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {r : ℝ} {S : Set V} {x y z v w q : V} {L : Submodule ℤ V}
    {i j k n : ℕ} {p : ℕ → V}


lemma positive_sq (h : 0 < ⟪v,q⟫) : 0 < ‖v‖^2 := by
  apply pow_pos
  exact norm_pos_iff.mpr fun he => by simp [he] at h

namespace Chain

variable (c : Chain S r p n)
include c

lemma separate {a b d e : ℕ} (ha : a ≤ n) (hb : b ≤ n) (hd : d ≤ n) (he : e ≤ n)
    (h₁ : a ≠ d) (h₂ : a ≠ e) (h₃ : b ≠ d) (h₄ : b ≠ e) :
    ⟪p a - p b,p d - p e⟫ = 0 := by
  have h := quad (p := p) ha hb hd he
  rw [c.side _ ha _ he h₂,c.side _ hb _ hd h₃,c.side _ ha _ hd h₁,c.side _ hb _ he h₄] at h
  linarith

variable (b : Base S L r q) (m : Longest S r n)
include b m

lemma unique_hook (hx : x ∈ S) (hy : y ∈ S) (a : Hook p n i x r) (d : Hook p n j y r) :
    x = y := by
  by_contra h
  obtain ⟨hi,hi'⟩ := c.interior b m hx a
  obtain ⟨hj,hj'⟩ := c.interior b m hy d
  let u := min i j
  let v := max i j + 1
  have hu : 0 < u := lt_min hi hj
  have hv : v < n := by unfold v;omega
  have he : u < v := by unfold u v;omega
  have hc := c.separate (a := n) (b := 0) (d := v) (e := u)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  have hpos : 0 < ⟪x+y+((p n-p 0)+(p v-p u)),q⟫ := by
    simp only [inner_add_left,inner_sub_left]
    linarith [b.positive _ hx,b.positive _ hy,c.increasing b he hv.le,
      c.increasing b c.length le_rfl]
  have hh := positive_sq hpos
  simp only [norm_add_sq_real,inner_add_left,inner_add_right] at hh
  rw [(b.roots hx).2,(b.roots hy).2,c.side _ le_rfl _ (Nat.zero_le _) (by omega),
    c.side _ hv.le _ (by omega) he.ne',hc,a.drop 0 (Nat.zero_le _) n le_rfl (by omega),
    d.drop 0 (Nat.zero_le _) n le_rfl (by omega),
    a.drop _ (min_le_left ..) _ hv.le (by unfold v;omega),
    d.drop _ (min_le_right ..) _ hv.le (by unfold v;omega)] at hh
  linarith [b.nonpos hx hy h]

lemma silent (hx : x ∈ S) (a : Hook p n k x r) (hy : y ∈ S)
    (ho : y ∉ nodes p n) (hne : y ≠ x) (hi : i ≤ n) (hj : j ≤ n) :
    ⟪y,p j-p i⟫ = 0 := by
  have he (u) (hu : u ≤ n) : ⟪y,p u⟫ = ⟪y,p 0⟫ := by
    induction u with
    | zero => rfl
    | succ u ih =>
      rw [← ih (by omega),← sub_eq_zero,← inner_sub_right]
      exact by_contra fun hn => hne (c.unique_hook b m hy hx (c.hook b hy ho hu hn) a)
  rw [inner_sub_right,he j hj,he i hi,sub_self]

end Chain

structure TripleSum (x q v : V) (r : ℝ) : Prop where
  pos : 0 < ⟪v,q⟫
  size : ‖v‖^2 = 6*r
  pairing : ⟪x,v⟫ = -(3*r)

def tripleSum (p : ℕ → V) (a : ℕ) :=
  (p a - p 0) + (p (a+1) - p 1) + (p (a+2) - p 2)

lemma Chain.three (c : Chain S r p n) (b : Base S L r q) (a : Hook p n k x r)
    (hk : 2 ≤ k) (hj : k < j) (hn : j+2 ≤ n) :
    TripleSum x q (tripleSum p j) r := by
  unfold tripleSum
  constructor
  · simp only [inner_add_left,inner_sub_left]
    linarith [c.increasing b (show 0 < j by omega) (by omega),
      c.increasing b (show 1 < j+1 by omega) (by omega),
      c.increasing b (show 2 < j+2 by omega) (by omega)]
  · simp only [norm_add_sq_real,inner_add_left]
    repeat rw [c.separate (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)]
    repeat rw [c.side _ (by omega) _ (by omega) (by omega)]
    ring
  simp only [inner_add_right]
  repeat rw [a.drop _ (by omega) _ (by omega) (by omega)]
  ring
end
end PolarHeat.ADE
