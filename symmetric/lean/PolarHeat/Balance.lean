/-
Shell balance at critical points and its geometric consequences.
All conditions here are Euclidean. The time-series argument is separate.
-/
import PolarHeat.Simplex
import Mathlib.Tactic.Module

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- q is a strict convex combination of all the nearest periods. -/
def Contact (L : Submodule ℤ V) (q : V) : Prop :=
  ∃ s : Finset V, (∀ z, z ∈ s ↔ Nearest L q z) ∧
    ∃ a : V → ℝ, (∀ z ∈ s, 0 < a z) ∧ ∑ z ∈ s, a z = 1 ∧ ∑ z ∈ s, a z • (q - z) = 0

/-- Every distance shell, including shells after the first, has centroid q. -/
def Balanced (L : Submodule ℤ V) : Prop :=
  ∀ ⦃q⦄, Contact L q → ∀ (d : ℝ) (s : Finset V), (∀ z, z ∈ s ↔ z ∈ L ∧ ‖q - z‖ ^ 2 = d) →
    ∑ z ∈ s, (q - z) = 0

variable {L : Submodule ℤ V} {r : ℝ} {s : Finset V} {q v w : V}

lemma Triple.contact (h : Triple L q v w) : Contact L q := by
  classical
  obtain ⟨a, b, ha, hb, hsum, hq⟩ := h.interior
  have hv := h.first.symm
  have hw := h.second.symm
  have hvw := h.sep
  refine ⟨{0, v, w}, fun z => by simp [h.points], fun z =>
    if z = 0 then 1 - (a + b) else if z = v then a else b, ?_, ?_, ?_⟩
  · intro z hz
    dsimp only
    split_ifs <;> first | assumption | linarith
  · simp [hv, hw, hvw, h.first, h.second, h.sep.symm]
  · simp only [sum_insert, mem_insert, mem_singleton, hv, hw, hvw, or_self, not_false_eq_true,
      sum_singleton, if_true, h.first, h.second, h.sep.symm, if_false, sub_zero]
    rw [hq]
    module

lemma Balanced.triangle (B : Balanced L) : TriangleLaw L := by
  classical
  intro q v w h
  have he : ∀ z, z ∈ ({0, v, w} : Finset V) ↔ z ∈ L ∧ ‖q - z‖ ^ 2 = ‖q‖ ^ 2 := by
    intro z
    simp only [mem_insert, mem_singleton, ← h.points]
    constructor
    · intro hz
      exact ⟨hz.1, by rw [hz.eq_dist h.center, sub_zero]⟩
    · rintro ⟨hz, he⟩
      rw [h.center.nearest_iff hz]
      rw [norm_sub_sq_real] at he
      linarith
  have heq := B h.contact _ _ he
  simp [h.first.symm, h.second.symm, h.sep] at heq
  have he' (x : V) := congrArg (fun t => ⟪t, x⟫) heq
  simp only [inner_add_left, inner_zero_left] at he'
  apply h.equilateral <;> rw [add_assoc] <;> apply he'

lemma Clique.contact (h : Clique L r s) (m : Minimum L r) : Contact L (center s) := by
  classical
  have hn : (0 : V) ∉ s := fun hs => m.ne (h.vertex _ hs) rfl
  have hp : 0 < (s.card : ℝ) + 1 := by positivity
  refine ⟨Insert.insert 0 s, fun z => by simp [h.contacts m], fun _ => ((s.card : ℝ) + 1)⁻¹,
    fun _ _ => inv_pos.mpr hp, ?_, ?_⟩
  · rw [sum_const, card_insert_of_notMem hn, nsmul_eq_mul, Nat.cast_add_one, mul_inv_cancel₀ hp.ne']
  · rw [← smul_sum, sum_sub_distrib, sum_const, sum_insert hn, zero_add, card_insert_of_notMem hn,
      ← Nat.cast_smul_eq_nsmul ℝ, Nat.cast_add_one, center_scale, sub_self, smul_zero]


lemma Balanced.extensions (B : Balanced L) (m : Minimum L r) (h : Clique L r s)
    {E : Finset V} (hE : ∀ z, z ∈ E ↔ Extends L r s z) :
    (E.card : ℝ) • center s = ∑ z ∈ E, z := by
  have e := B (h.contact m) _ E (fun z => (hE z).trans (h.next m z).symm)
  rw [sum_sub_distrib, sum_const, sub_eq_zero, ← Nat.cast_smul_eq_nsmul ℝ] at e
  exact e
end
end PolarHeat
