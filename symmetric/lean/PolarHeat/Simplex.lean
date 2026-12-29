/-
Contact simplices and the shell immediately after them.
The bound is a sum of shortest-vector inequalities. It applies
before identifying the root lattice or even proving it is integral.
-/
import PolarHeat.FirstSplit

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {L : Submodule ℤ V} {r : ℝ} {s : Finset V} {v w z : V}

structure Clique (L : Submodule ℤ V) (r : ℝ) (s : Finset V) : Prop where
  vertex : ∀ v ∈ s, v ∈ Roots L r
  gram : ∀ v ∈ s, ∀ w ∈ s, v ≠ w → ⟪v, w⟫ = r

def Extends (L : Submodule ℤ V) (r : ℝ) (s : Finset V) (z : V) : Prop :=
  z ∈ Roots L r ∧ ∀ v ∈ s, ⟪v, z⟫ = r

def center (s : Finset V) : V := ((s.card : ℝ) + 1)⁻¹ • ∑ v ∈ s, v

lemma center_scale (s : Finset V) :
    ((s.card : ℝ) + 1) • center s = ∑ v ∈ s, v :=
  smul_inv_smul₀ (by positivity) _

lemma center_inner (s : Finset V) (z : V) :
    ((s.card : ℝ) + 1) * ⟪center s, z⟫ = ∑ v ∈ s, ⟪v, z⟫ := by
  rw [← real_inner_smul_left, center_scale, sum_inner]

lemma Clique.bisector (h : Clique L r s) (hv : v ∈ s) : ⟪center s, v⟫ = r := by
  classical
  apply mul_left_cancel₀ (by positivity : (s.card : ℝ) + 1 ≠ 0)
  rw [center_inner]
  have he (w) (hw : w ∈ s) : ⟪w, v⟫ = r + if w = v then r else 0 := by
    by_cases e : w = v
    · rw [e, real_inner_self_eq_norm_sq, (h.vertex v hv).2, if_pos rfl]
      ring
    · rw [h.gram w hw v hv e, if_neg e, add_zero]
  rw [sum_congr rfl he, sum_add_distrib, sum_const, sum_ite_eq', if_pos hv, nsmul_eq_mul]
  ring

lemma Extends.not_mem (h : Minimum L r) (hz : Extends L r s z) : z ∉ s := by
  intro hzs
  have e := hz.2 z hzs
  rw [real_inner_self_eq_norm_sq, hz.1.2] at e
  linarith [h.pos]

lemma Clique.insert [DecidableEq V] (h : Clique L r s) (hz : Extends L r s z) :
    Clique L r (insert z s) := by
  constructor
  · intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact hz.1
    · exact h.vertex v hv
  · intro v hv w hw he
    rcases mem_insert.mp hv with hv' | hv' <;> rcases mem_insert.mp hw with hw' | hw'
    · exact (he (hv'.trans hw'.symm)).elim
    · rw [hv', real_inner_comm]
      exact hz.2 _ hw'
    · rw [hw']
      exact hz.2 _ hv'
    · exact h.gram v hv' w hw' he

lemma Clique.identity (h : Clique L r s) (z : V) :
    (s.card + 1 : ℝ) * (‖center s - z‖ ^ 2 - ‖center s‖ ^ 2) =
      ‖z‖ ^ 2 + ∑ v ∈ s, (‖v - z‖ ^ 2 - 2 * r) := by
  have he (v) (hv : v ∈ s) : ‖v - z‖ ^ 2 - 2 * r = ‖z‖ ^ 2 - 2 * ⟪v, z⟫ := by
    rw [norm_sub_sq_real, (h.vertex v hv).2]
    ring
  rw [sum_congr rfl he, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← center_inner,
    norm_sub_sq_real]
  ring


lemma Clique.gap (h : Clique L r s) (m : Minimum L r) (hz : z ∈ L) (hz0 : z ≠ 0)
    (hzs : z ∉ s) :
    2 * r ≤ (s.card + 1 : ℝ) * (‖center s - z‖ ^ 2 - ‖center s‖ ^ 2) ∧
    ((s.card + 1 : ℝ) * (‖center s - z‖ ^ 2 - ‖center s‖ ^ 2) = 2 * r ↔ Extends L r s z) := by
  rw [h.identity]
  have hn (v) (hv : v ∈ s) : 0 ≤ ‖v - z‖ ^ 2 - 2 * r :=
    sub_nonneg.mpr (m.lower _ (L.sub_mem (h.vertex v hv).1 hz)
      (sub_ne_zero.mpr (fun e => hzs (e ▸ hv))))
  have hm := m.lower z hz hz0
  have hs := sum_nonneg hn
  refine ⟨by linarith, ?_⟩
  constructor
  · intro e
    have he := (sum_eq_zero_iff_of_nonneg hn).mp (by linarith)
    refine ⟨⟨hz, by linarith⟩, fun v hv => ?_⟩
    have hv' := he v hv
    rw [norm_sub_sq_real, (h.vertex v hv).2] at hv'
    linarith
  · intro e
    rw [e.1.2, add_eq_left, sum_eq_zero_iff_of_nonneg hn]
    intro v hv
    rw [norm_sub_sq_real, (h.vertex v hv).2, e.1.2, e.2 v hv]
    ring

lemma Clique.cell (h : Clique L r s) (m : Minimum L r) : InCell L (center s) := by
  rw [cell_iff]
  intro z hz
  by_cases hz0 : z = 0
  · simp [hz0]
  by_cases hzs : z ∈ s
  · rw [h.bisector hzs, (h.vertex z hzs).2]
  have hp : 0 < (s.card + 1 : ℝ) * (‖center s - z‖ ^ 2 - ‖center s‖ ^ 2) :=
    (mul_pos two_pos m.pos).trans_le (h.gap m hz hz0 hzs).1
  have := pos_of_mul_pos_right hp (by positivity)
  rw [norm_sub_sq_real] at this
  linarith

lemma Clique.contacts (h : Clique L r s) (m : Minimum L r) (z : V) :
    Nearest L (center s) z ↔ z = 0 ∨ z ∈ s := by
  constructor
  · intro e
    by_contra! hn
    have hle := (h.gap m e.1 hn.1 hn.2).1
    rw [e.eq_dist (h.cell m), sub_zero, sub_self, mul_zero] at hle
    linarith [m.pos]
  · rintro (rfl | hz)
    · exact h.cell m
    · rw [(h.cell m).nearest_iff (h.vertex z hz).1, h.bisector hz, (h.vertex z hz).2]


lemma Clique.next (h : Clique L r s) (m : Minimum L r) (z : V) :
    (z ∈ L ∧ ‖center s - z‖ ^ 2 = ‖center s‖ ^ 2 + 2 * r / (s.card + 1 : ℝ)) ↔
    Extends L r s z := by
  have hd : 0 < (s.card : ℝ) + 1 := by positivity
  rw [← sub_eq_iff_eq_add', eq_div_iff hd.ne', mul_comm _ ((s.card : ℝ) + 1)]
  constructor
  · rintro ⟨hz, he⟩
    by_cases hn : z = 0 ∨ z ∈ s
    · rw [((h.contacts m z).mpr hn).eq_dist (h.cell m), sub_zero, sub_self, mul_zero] at he
      linarith [m.pos]
    rw [not_or] at hn
    exact (h.gap m hz hn.1 hn.2).2.mp he
  · intro e
    exact ⟨e.1.1, (h.gap m e.1.1 (m.ne e.1) (Extends.not_mem m e)).2.mpr e⟩
end
end PolarHeat
