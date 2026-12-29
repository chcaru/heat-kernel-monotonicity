/-
Euclidean nearest-point tests, circumcentres, and strict barycentric
relations. Lengths are not normalized. The period group need not have
full rank.
-/
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- All shortest lifts at the same time. In particular ties are retained. -/
def Nearest (L : Submodule ℤ V) (q z : V) : Prop :=
  z ∈ L ∧ ∀ y ∈ L, ‖q - z‖ ≤ ‖q - y‖

def InCell (L : Submodule ℤ V) (q : V) : Prop := Nearest L q 0

variable {L : Submodule ℤ V} {q x y z v w : V}

lemma cell_iff : InCell L q ↔ ∀ y ∈ L, 2 * ⟪q, y⟫ ≤ ‖y‖ ^ 2 := by
  simp only [InCell, Nearest, L.zero_mem, true_and, sub_zero]
  refine forall_congr' fun y => forall_congr' fun _ => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real]
  constructor <;> intro <;> linarith

omit [InnerProductSpace ℝ V] in
lemma Nearest.translate (h : Nearest L q z) : InCell L (q - z) := by
  refine ⟨L.zero_mem, fun y hy => ?_⟩
  rw [sub_zero, sub_sub]
  exact h.2 _ (L.add_mem h.1 hy)

lemma InCell.smul (h : InCell L q) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    InCell L (s • q) := by
  rw [cell_iff] at h ⊢
  intro y hy
  rw [real_inner_smul_left, ← mul_assoc, mul_comm (2 : ℝ), mul_assoc]
  exact (mul_le_mul_of_nonneg_left (h y hy) hs.1).trans
    (mul_le_of_le_one_left (sq_nonneg _) hs.2)

lemma InCell.nearest_iff (h : InCell L q) (hz : z ∈ L) :
    Nearest L q z ↔ 2 * ⟪q, z⟫ = ‖z‖ ^ 2 := by
  have he : Nearest L q z ↔ ‖q - z‖ ≤ ‖q‖ :=
    ⟨fun e => by simpa using e.2 0 L.zero_mem,
     fun e => ⟨hz, fun y hy => by simpa using e.trans (by simpa using h.2 y hy : ‖q‖ ≤ ‖q - y‖)⟩⟩
  rw [he, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sub_sq_real]
  have := cell_iff.mp h z hz
  constructor <;> intro <;> linarith

omit [InnerProductSpace ℝ V] in
lemma Nearest.eq_dist (h : Nearest L q z) (hy : Nearest L q y) : ‖q - z‖ = ‖q - y‖ :=
  le_antisymm (h.2 _ hy.1) (hy.2 _ h.1)

lemma inner_bound_of_sub {r : ℝ} (h : r ≤ ‖x - z‖ ^ 2) :
    2 * ⟪x, z⟫ ≤ ‖x‖ ^ 2 + ‖z‖ ^ 2 - r := by
  rw [norm_sub_sq_real] at h
  linarith

lemma min_inner_bound (h : ‖x‖ ^ 2 ≤ ‖x - z‖ ^ 2) :
    2 * ⟪x, z⟫ ≤ ‖z‖ ^ 2 := by
  linarith [inner_bound_of_sub h]

/-- Interior barycentric contact of precisely three lifts, based at the origin. -/
structure Triple (L : Submodule ℤ V) (q v w : V) : Prop where
  first : v ≠ 0
  second : w ≠ 0
  sep : v ≠ w
  points : ∀ z, Nearest L q z ↔ z = 0 ∨ z = v ∨ z = w
  interior : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ a + b < 1 ∧ q = a • v + b • w

lemma Triple.center (h : Triple L q v w) : InCell L q := (h.points 0).mpr (.inl rfl)

lemma Triple.left (h : Triple L q v w) : Nearest L q v := (h.points v).mpr (.inr (.inl rfl))

lemma Triple.right (h : Triple L q v w) : Nearest L q w := (h.points w).mpr (.inr (.inr rfl))

lemma Triple.bisectors (h : Triple L q v w) :
    2 * ⟪q, v⟫ = ‖v‖ ^ 2 ∧ 2 * ⟪q, w⟫ = ‖w‖ ^ 2 :=
  ⟨(h.center.nearest_iff h.left.1).mp h.left, (h.center.nearest_iff h.right.1).mp h.right⟩

/-- For a critical triple the first Gaussian shell has zero projection
on its affine plane only in the equilateral case. -/
lemma Triple.equilateral (h : Triple L q v w)
    (hv : ⟪q, v⟫ + ⟪q - v, v⟫ + ⟪q - w, v⟫ = 0)
    (hw : ⟪q, w⟫ + ⟪q - v, w⟫ + ⟪q - w, w⟫ = 0) :
    2 * ⟪v, w⟫ = ‖v‖ ^ 2 ∧ ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
  obtain ⟨ea, eb⟩ := h.bisectors
  simp only [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm v w] at hv hw
  constructor <;> linarith

/-- A rigidity property of the period lattice. -/
def TriangleLaw (L : Submodule ℤ V) : Prop :=
  ∀ ⦃q v w⦄, Triple L q v w → 2 * ⟪v, w⟫ = ‖v‖ ^ 2 ∧ ‖w‖ ^ 2 = ‖v‖ ^ 2
end
end PolarHeat
