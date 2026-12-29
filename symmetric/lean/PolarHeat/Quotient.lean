/-
The norm of the quotient group, minimizing endpoints and lifts of
ordered triples. All claims use the metric on the actual quotient.
-/
import PolarHeat.Segment
import PolarHeat.Ray
import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.InnerProductSpace.Convex

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

abbrev Flat (L : Submodule ℤ V) := V ⧸ L.toAddSubgroup

def proj (L : Submodule ℤ V) : V →+ Flat L := QuotientAddGroup.mk' L.toAddSubgroup

variable {L : Submodule ℤ V} {x y : V}

omit [InnerProductSpace ℝ V] in
lemma proj_eq : proj L x = proj L y ↔ y - x ∈ L := by
  change QuotientAddGroup.mk x = (QuotientAddGroup.mk y : Flat L) ↔ _
  rw [QuotientAddGroup.eq, sub_eq_neg_add]
  rfl

omit [InnerProductSpace ℝ V] in
lemma proj_short (L : Submodule ℤ V) (x : V) : ‖proj L x‖ ≤ ‖x‖ :=
  QuotientAddGroup.norm_mk_le_norm

omit [InnerProductSpace ℝ V] in
theorem cell_dist : InCell L x ↔ ‖proj L x‖ = ‖x‖ := by
  constructor
  · intro h
    refine le_antisymm (proj_short L x) ?_
    rw [QuotientAddGroup.norm_eq_infDist]
    refine (Metric.le_infDist (s := {m | proj L m = proj L x}) ⟨x, rfl⟩).mpr ?_
    intro y he
    rw [dist_zero_left]
    have hxy : x - y ∈ L := proj_eq.mp he
    simpa using h.2 (x - y) hxy
  · intro e
    refine ⟨L.zero_mem, fun z hz => ?_⟩
    have he : proj L (x - z) = proj L x := proj_eq.mpr (by simpa using hz)
    rw [sub_zero, ← e, ← he]
    exact proj_short L _

lemma short_lift [FiniteDimensional ℝ V] [DiscreteTopology L] (p : Flat L) :
    ∃ x, proj L x = p ∧ InCell L x := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective p
  obtain ⟨z, hz⟩ := exists_nearest L x
  exact ⟨x - z, proj_eq.mpr (by simpa using hz.1), hz.translate⟩

lemma segment_dist (hx : InCell L x) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1) :
    dist (proj L (a • x)) (proj L (b • x)) = |a - b| * ‖x‖ := by
  wlog h : b ≤ a generalizing a b
  · rw [dist_comm, abs_sub_comm]
    exact this hb ha (le_of_not_ge h)
  have hs : a - b ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨sub_nonneg.mpr h, by linarith [ha.2, hb.1]⟩
  rw [dist_eq_norm, ← map_sub, ← sub_smul, cell_dist.mp (hx.smul hs), norm_smul, Real.norm_eq_abs]

theorem segment_lift (hx : InCell L x) : Segment (fun t : ℝ => proj L (t • x)) := by
  intro a ha b hb
  dsimp only
  rw [segment_dist hx ha hb, zero_smul, one_smul, map_zero, dist_zero_left, cell_dist.mp hx]

lemma euclidean_between (he : ‖x + y‖ = ‖x‖ + ‖y‖) :
    ∃ a ∈ Set.Icc (0 : ℝ) 1, x = a • (x + y) := by
  by_cases hx : x = 0
  · exact ⟨0, by simp, by simp [hx]⟩
  obtain ⟨r, hr, rfl⟩ := (sameRay_iff_norm_add.mpr he).exists_nonneg_left hx
  have hp : 0 < 1 + r := by linarith
  refine ⟨(1 + r)⁻¹, ⟨(inv_pos.mpr hp).le, inv_le_one_of_one_le₀ (by linarith)⟩, ?_⟩
  rw [show x + r • x = (1+r) • x by rw [add_smul, one_smul], inv_smul_smul₀ hp.ne']


/-- The minimizing representatives of successive differences add
without a loss of length. This works at a cut point with ties. -/
lemma lift_between [FiniteDimensional ℝ V] [DiscreteTopology L]
    {p a b : Flat L} (h : dist p a + dist a b = dist p b) :
    ∃ z, InCell L z ∧ proj L z = b - p ∧
      ∃ u ∈ Set.Icc (0 : ℝ) 1, proj L (u • z) = a - p := by
  obtain ⟨x, ex, hx⟩ := short_lift (a - p)
  obtain ⟨y, ey, hy⟩ := short_lift (b - a)
  have ez : proj L (x + y) = b - p := by rw [map_add, ex, ey]; abel
  rw [dist_eq_norm', dist_eq_norm' a, dist_eq_norm' p b, ← ex, ← ey, ← ez,
    cell_dist.mp hx, cell_dist.mp hy] at h
  have he := (norm_add_le x y).antisymm (h.trans_le (proj_short L _))
  obtain ⟨u, hu, eu⟩ := euclidean_between he
  exact ⟨x+y, cell_dist.mpr (h.symm.trans he.symm), ez, u, hu, by rw [← eu, ex]⟩
end
end PolarHeat
