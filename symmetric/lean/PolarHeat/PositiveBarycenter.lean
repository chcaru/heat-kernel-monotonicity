/-
Every point of the relative interior of a finite convex hull has a strictly positive barycentric presentation.
-/
import PolarHeat.RelativeExtension
import Mathlib.Analysis.Convex.Combination

open Finset Real Filter MeasureTheory Module
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {L : Submodule ℤ V} [DiscreteTopology L] [IsZLattice ℝ L]
    {t s r : ℝ} {x y q v w z : V}

omit [FiniteDimensional ℝ V] in
theorem positive_barycenter (B : Finset V)
    (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (B : Set V))) :
    ∃ a : V → ℝ, (∀ z ∈ B,0 < a z) ∧ ∑ z ∈ B,a z = 1 ∧ ∑ z ∈ B,a z • (q-z) = 0 := by
  have hq' : q ∈ convexHull ℝ (B : Set V) := by
    obtain ⟨x,hx,rfl⟩ := hq
    have h := interior_subset hx
    exact h
  have hB := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨_,hq'⟩)
  let u : V → ℝ := fun _ => (B.card:ℝ)⁻¹
  have hn : 0 < (B.card:ℝ) := by exact_mod_cast card_pos.mpr hB
  have hu : ∑ z ∈ B, u z = 1 := by simp [u,hn.ne']
  have hU : B.centerMass u id ∈ convexHull ℝ (B : Set V) :=
    Finset.mem_convexHull.mpr ⟨u,fun _ _ => (inv_pos.mpr hn).le,hu,rfl⟩
  obtain ⟨t,ht,he⟩ := relative_extension hq hU
  obtain ⟨w,hw,hw',hwq⟩ := Finset.mem_convexHull.mp he
  refine ⟨fun z => (1+t)⁻¹ * (w z+t*u z),fun z hz =>
    mul_pos (by positivity) (add_pos_of_nonneg_of_pos (hw _ hz) (mul_pos ht (inv_pos.mpr hn))),?_,?_⟩
  · rw [← mul_sum,sum_add_distrib,← mul_sum,hw',hu,mul_one,inv_mul_cancel₀ (by positivity)]
  rw [B.centerMass_eq_of_sum_1 id hu,B.centerMass_eq_of_sum_1 id hw'] at hwq
  simp only [id_eq] at hwq
  simp only [smul_sub,sum_sub_distrib,← Finset.sum_smul,sum_add_distrib,hw',hu,
    one_smul,mul_smul,add_smul,← Finset.smul_sum]
  rw [hwq]
  field_simp
  module
end
end PolarHeat
