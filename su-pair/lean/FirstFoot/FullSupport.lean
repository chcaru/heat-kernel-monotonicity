/-
The poles provide strictly positive mass at every integer.
-/
import FirstFoot.TwoTails
import FirstFoot.ArrayLaw

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace IntegerLaw

def Full (p : IntegerLaw) := ∀ j, 0 < p.mass j

theorem some_mass (p : IntegerLaw) : ∃ j, 0 < p.mass j := by
  by_contra! he
  have h : p.mass = (fun _ => 0) := funext fun j => le_antisymm (he j) (p.positive j)
  have hp := p.probability
  rw [h] at hp
  exact one_ne_zero (hp.unique hasSum_zero)

theorem Full.left {q : IntegerLaw} (hq : Full q) (p : IntegerLaw) : Full (p.plus q) := by
  intro j
  obtain ⟨i,hi⟩ := p.some_mass
  have h := p.plus_lower q i (j-i)
  rw [add_sub_cancel] at h
  exact (mul_pos hi (hq (j-i))).trans_le h

theorem Full.right {p : IntegerLaw} (hp : Full p) (q : IntegerLaw) : Full (p.plus q) := by
  rw [plus_swap]
  exact hp.left q

theorem geom_pos {a : ℝ} (ha : a ∈ Set.Ioo 0 1) {j : ℤ} (hj : 0 ≤ j) :
    0 < (geom ha).mass j := by
  change 0 < geoMass a j
  rw [geoMass,if_pos hj]
  exact mul_pos (sub_pos.mpr ha.2) (pow_pos ha.1 _)

theorem paired_full {a b : ℝ} (ha : a ∈ Set.Ioo 0 1) (hb : b ∈ Set.Ioo 0 1) :
    Full ((geom ha).plus (geom hb).flip) := by
  intro j
  rcases le_total 0 j with hj|hj
  · have hu := (geom ha).plus_lower (geom hb).flip j 0
    rw [add_zero] at hu
    exact (mul_pos (geom_pos ha hj) (geom_pos hb (j := -(0:ℤ)) (neg_nonneg.mpr le_rfl))).trans_le hu
  have hu := (geom ha).plus_lower (geom hb).flip 0 j
  rw [zero_add] at hu
  exact (mul_pos (geom_zero ha) (geom_pos hb (neg_nonneg.mpr hj))).trans_le hu

theorem poles_full {n : ℕ} {T c : ℝ} {X : ℤ → ℝ} (hr : OrderedLift n T X) (ht : 0 < T)
    (hi : Inside X c) : Full (hr.poles ht hi) := by
  rw [OrderedLift.poles,Active.take_out _ 0]
  exact (paired_full (hr.right_geo hi 0) (hr.left_geo hi 0)).right _

end IntegerLaw

end
end HeatKernel.FirstFoot
