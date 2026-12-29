/-
A positive maximum over the closed unit cone. Its first variation
replaces pointwise differentiation of the positive-part map.
-/
import PolarHeat.PolarFlow
import Mathlib.Analysis.InnerProductSpace.Calculus

open Finset Real Filter
open scoped Topology

namespace PolarHeat.PDE
noncomputable section

open scoped RealInnerProductSpace ContDiff

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

structure Cone (P : Set V) : Prop where
  closed : IsClosed P
  add : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P
  scale : ∀ x ∈ P, ∀ a : ℝ, 0 ≤ a → a • x ∈ P

def unitPart (P : Set V) := P ∩ Metric.closedBall (0 : V) 1

structure Peak (P : Set V) (g : StrongDual ℝ V) (p : V) : Prop where
  inside : p ∈ unitPart P
  pos : 0 < g p
  best : ∀ q ∈ unitPart P, g q ≤ g p

variable {P : Set V} {g : StrongDual ℝ V} {p q : V}

lemma Cone.rescale (h : Cone P) (hq : q ∈ P) : ‖q‖⁻¹ • q ∈ unitPart P := by
  refine ⟨h.scale q hq _ (by positivity), ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity)]
  exact inv_mul_le_one

lemma Peak.bound (h : Peak P g p) (hc : Cone P) (hq : q ∈ P) : g q ≤ ‖q‖ * g p := by
  by_cases he : q = 0
  · simp [he]
  have hl := h.best _ (hc.rescale hq)
  rw [map_smul, smul_eq_mul, inv_mul_le_iff₀ (norm_pos_iff.mpr he)] at hl
  exact hl

lemma Peak.unit (h : Peak P g p) (hc : Cone P) : ‖p‖ = 1 := by
  have hl : ‖p‖ ≤ 1 := by simpa using Metric.mem_closedBall.mp h.inside.2
  exact hl.antisymm (le_of_mul_le_mul_right (by simpa using h.bound hc h.inside.1) h.pos)

lemma Peak.variation (h : Peak P g p) (hc : Cone P) (hq : q ∈ P) :
    g q ≤ g p * ⟪p,q⟫ := by
  have hd : HasDerivAt (fun t : ℝ => p + t • q) q 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const q).const_add p
  have he := (g.hasFDerivAt.comp_hasDerivAt 0 hd).sub
    (hd.norm_sq.const_mul (g p / 2))
  have ha := h.unit hc
  have hr : g q - g p / 2 * (2 * ⟪p,q⟫) ≤ 0 := by
    simp only [zero_smul, add_zero] at he
    refine right_nonpos he ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hb := h.bound hc (hc.add p h.inside.1 _ (hc.scale q hq t (show 0 < t from ht).le))
    simp only [Pi.sub_apply, Function.comp_apply, zero_add, zero_smul, add_zero, ha]
    nlinarith [mul_nonneg h.pos.le (sq_nonneg (‖p + t • q‖ - 1))]
  linarith

lemma Peak.dissipate (h : Peak P g p) (hc : Cone P) (ha : 0 ≤ ⟪p,q⟫)
    (hi : ∃ c : ℝ, c • p - q ∈ P) : 0 ≤ g q := by
  obtain ⟨c,hc'⟩ := hi
  have he := h.variation hc hc'
  rw [map_sub, map_smul, smul_eq_mul, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, h.unit hc] at he
  nlinarith [mul_nonneg ha h.pos.le]
end
end PolarHeat.PDE
