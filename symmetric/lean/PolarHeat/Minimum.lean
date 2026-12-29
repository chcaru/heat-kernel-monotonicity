/-
Inner products on a shortest shell, and the first splitting step.
The scale r is half the shortest squared length.
-/
import PolarHeat.Discrete
import PolarHeat.Circumcentre

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

def Roots (L : Submodule ℤ V) (r : ℝ) : Set V := {v | v ∈ L ∧ ‖v‖ ^ 2 = 2 * r}

structure Minimum (L : Submodule ℤ V) (r : ℝ) : Prop where
  pos : 0 < r
  attained : (Roots L r).Nonempty
  lower : ∀ z ∈ L, z ≠ 0 → 2 * r ≤ ‖z‖ ^ 2

variable {L : Submodule ℤ V} {r : ℝ} {v w : V}

lemma exists_minimum [FiniteDimensional ℝ V] [DiscreteTopology L] (h : L ≠ ⊥) :
    ∃ r, Minimum L r := by
  obtain ⟨v, hv, hv0, hm⟩ := shortest_complement (S := ⊥) (L := L) (by simpa)
  simp only [Submodule.mem_bot] at hv0 hm
  refine ⟨‖v‖ ^ 2 / 2, half_pos (pow_pos (norm_pos_iff.mpr hv0) 2), ⟨v, hv, by ring⟩,
    fun z hz hne => ?_⟩
  linarith [hm z hz hne]

omit [InnerProductSpace ℝ V] in
lemma roots_neg (h : v ∈ Roots L r) : -v ∈ Roots L r :=
  ⟨L.neg_mem h.1, by rw [norm_neg, h.2]⟩

omit [InnerProductSpace ℝ V] in
lemma Minimum.ne (h : Minimum L r) (hv : v ∈ Roots L r) : v ≠ 0 := by
  have e := hv.2
  rintro rfl
  simp at e
  linarith [h.pos]

lemma Minimum.finite [FiniteDimensional ℝ V] [DiscreteTopology L] (h : Minimum L r) :
    (Roots L r).Finite := by
  obtain ⟨a, ha⟩ := h.attained
  refine (finite_period_ball L 0 ‖a‖).subset fun x hx => ⟨?_, hx.1⟩
  rw [Metric.mem_closedBall, dist_zero_right, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    hx.2, ha.2]

lemma Minimum.upper (h : Minimum L r) (hv : v ∈ Roots L r)
    (hw : w ∈ Roots L r) (hne : v ≠ w) : ⟪v, w⟫ ≤ r := by
  have e := h.lower _ (L.sub_mem hv.1 hw.1) (sub_ne_zero.mpr hne)
  rw [norm_sub_sq_real, hv.2, hw.2] at e
  linarith

lemma Minimum.angle (h : Minimum L r) (T : TriangleLaw L) (hv : v ∈ Roots L r)
    (hw : w ∈ Roots L r) (hne : v ≠ w) (hp : 0 < ⟪v, w⟫) : ⟪v, w⟫ = r := by
  have hu := h.upper hv hw hne
  obtain ⟨q, hq⟩ := exists_triple hv.1 hw.1 (h.ne hv) (by rw [hv.2, hw.2]) hp
      (by linarith [hv.2]) (fun z hz _ hvz hwz => .inl ⟨by
        rw [hv.2]
        exact h.lower _ (L.sub_mem hv.1 hz) (sub_ne_zero.mpr hvz.symm), by
        rw [hw.2]
        exact h.lower _ (L.sub_mem hw.1 hz) (sub_ne_zero.mpr hwz.symm)⟩)
  linarith [(T hq).1, hv.2]

lemma Minimum.inner_cases (h : Minimum L r) (T : TriangleLaw L)
    (hv : v ∈ Roots L r) (hw : w ∈ Roots L r) :
    v = w ∨ v = -w ∨ ⟪v, w⟫ = r ∨ ⟪v, w⟫ = -r ∨ ⟪v, w⟫ = 0 := by
  by_cases he : v = w
  · exact .inl he
  by_cases hn : v = -w
  · exact .inr (.inl hn)
  right; right
  rcases lt_trichotomy 0 ⟪v, w⟫ with hp | hp | hp
  · exact .inl (h.angle T hv hw he hp)
  · exact .inr (.inr hp.symm)
  · have e := h.angle T hv (roots_neg hw) hn (by rw [inner_neg_right]; linarith)
    rw [inner_neg_right] at e
    exact .inr (.inl (by linarith))

lemma roots_diff (hv : v ∈ Roots L r) (hw : w ∈ Roots L r) (e : ⟪v, w⟫ = r) :
    v - w ∈ Roots L r := by
  refine ⟨L.sub_mem hv.1 hw.1, ?_⟩
  rw [norm_sub_sq_real, e, hv.2, hw.2]
  ring
end
end PolarHeat
