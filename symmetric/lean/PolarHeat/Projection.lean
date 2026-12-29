/-
Projection to the span of the chamber. A transverse variable
contributes an independent Gaussian even to the tangential derivative.
This lets us use the ambient Laplacian for lower-rank factors.
-/
import PolarHeat.Fold

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {L : Submodule ℤ V} {W : Submodule ℝ V} {F : Set (Mirror V)}
    {x y z v : V}

lemma inner_project (hy : y ∈ W) (x : V) : ⟪y,W.starProjection x⟫ = ⟪y,x⟫ := by
  rw [← W.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr hy]

lemma project_cell (h : ∀ z ∈ L, z ∈ W) (hx : InCell L x) : InCell L (W.starProjection x) := by
  rw [cell_iff] at hx ⊢
  intro z hz
  rw [W.inner_starProjection_left_eq_right, Submodule.starProjection_eq_self_iff.mpr (h z hz)]
  exact hx z hz

lemma project_region (h : ∀ w ∈ F, w.n ∈ W) (hx : x ∈ region F) :
    W.starProjection x ∈ region F := by
  intro w hw
  rw [Mirror.Holds, inner_project (h _ hw)]
  exact hx w hw

lemma bell_split (s : ℝ) (x : V) (hz : z ∈ W) :
    bell s (x - z) = bell s (x - W.starProjection x) * bell s (W.starProjection x - z) := by
  have ho := (W.mem_orthogonal' _).mp (Submodule.sub_starProjection_mem_orthogonal x)
    _ (W.sub_mem (W.starProjection_apply_mem x) hz)
  have he := norm_add_sq_real (x - W.starProjection x) (W.starProjection x - z)
  rw [sub_add_sub_cancel, ho, mul_zero, add_zero] at he
  rw [bell, bell, bell, he, mul_add, exp_add]

lemma theta_split (h : ∀ z ∈ L, z ∈ W) (s : ℝ) (x : V) :
    theta L s x = bell s (x - W.starProjection x) * theta L s (W.starProjection x) := by
  unfold theta
  rw [← tsum_mul_left]
  exact tsum_congr fun z => bell_split s x (h z z.2)

open Gaussian

lemma tilted_split (h : ∀ z ∈ L, z ∈ W) (hv : v ∈ W) (s : ℝ) (x : V) :
    tilted L s v x = bell s (x - W.starProjection x) * tilted L s v (W.starProjection x) := by
  unfold tilted flow A
  rw [mul_left_comm (bell ..)]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun z => ?_
  rw [bell_split s x (h z z.2), inner_sub_left, inner_sub_left, W.inner_starProjection_left_eq_right,
    Submodule.starProjection_eq_self_iff.mpr hv]
  ring

omit [FiniteDimensional ℝ V] [InnerProductSpace ℝ V] in
lemma bell_one {s : ℝ} (hs : 0 ≤ s) (x : V) : bell s x ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (sq_nonneg _))

lemma tilted_upper {s : ℝ} (hs : 0 < s) (h : ∀ z ∈ L, z ∈ W)
    (hW : ∀ w ∈ F, w.n ∈ W) (hv : v ∈ W) {c : ℝ} (hc : 0 < c)
    (hm : ∀ y ∈ region F, y ∈ W → tilted L s v y ≤ c) (x : V) (hx : x ∈ region F) :
    tilted L s v x ≤ c := by
  rw [tilted_split h hv]
  exact (mul_le_mul_of_nonneg_left (hm _ (project_region hW hx) (W.starProjection_apply_mem x))
    (exp_pos _).le).trans (mul_le_of_le_one_left hc.le (bell_one hs.le _))
end
end PolarHeat
