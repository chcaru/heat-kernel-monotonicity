/-
A uniform quadratic Taylor estimate for the rational logarithmic derivative, including incident roots through zero.
-/
import PolarHeat.TransferJets

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Face
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

variable {X : Type} [TopologicalSpace X]

open PDE
open scoped ContDiff

variable {ι : Type} [Fintype ι] {R : ι → Factor V} {P : Patch V X}
    {q d y x : V} {G : ℝ → V → ℝ} {ε : ℝ}


def linearTerm (R : ι → Factor V) (q d y : V) : ℝ :=
  ∑ i, -(R i).m / 2 * ⟪(R i).a,d⟫ * ⟪(R i).a,y⟫ / ⟪(R i).a,q⟫^2

lemma reciprocal (c : ℝ) (a q : V) (hc : ⟪a,q⟫ = 0 → c = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 (0:V),
    |c/⟪a,q+y⟫ - c/⟪a,q⟫ - (-c*⟪a,y⟫/⟪a,q⟫^2)| ≤ C*‖y‖^2 := by
  by_cases he : ⟪a,q⟫ = 0
  · exact ⟨0,le_rfl,Eventually.of_forall fun _ => by simp [hc he]⟩
  let f (y : V) := c / (⟪a,q⟫^2*⟪a,q+y⟫)
  have hf : ContinuousAt f 0 := by
    exact continuousAt_const.div (by fun_prop) (by simpa using mul_ne_zero (pow_ne_zero 2 he) he)
  let K := |f 0|+1
  have hk : 0 < K := by unfold K;positivity
  have hb : ∀ᶠ y in 𝓝 (0:V), |f y| < K := hf.abs.eventually (gt_mem_nhds (by unfold K;linarith))
  have hn : ∀ᶠ y in 𝓝 (0:V), ⟪a,q+y⟫ ≠ 0 :=
    (show ContinuousAt (fun y => ⟪a,q+y⟫) 0 by fun_prop).eventually_ne (by simpa)
  refine ⟨K * ‖a‖^2,by positivity,?_⟩
  filter_upwards [hb,hn] with y hy hy'
  have hid : c/⟪a,q+y⟫ - c/⟪a,q⟫ - (-c*⟪a,y⟫/⟪a,q⟫^2) = f y * ⟪a,y⟫^2 := by
    unfold f
    field_simp
    rw [inner_add_right]
    ring
  rw [hid,abs_mul,abs_pow,mul_assoc,← mul_pow]
  exact mul_le_mul hy.le (pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) _)
    (sq_nonneg _) hk.le

lemma Tangent.quadratic (h : Tangent R q d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ y in 𝓝 (0:V),
    |rational R d (q+y) - rational R d q - linearTerm R q d y| ≤ C * ‖y‖^2 := by
  choose C hc hb using fun i =>
    reciprocal ((R i).m / 2 * ⟪(R i).a,d⟫) (R i).a q
      (fun he => by rw [h i (by simp [he]),mul_zero])
  refine ⟨∑ i, C i,sum_nonneg (fun i _ => hc i),?_⟩
  filter_upwards [eventually_all.mpr hb] with y hy
  unfold rational linearTerm
  rw [← sum_sub_distrib,← sum_sub_distrib,sum_mul]
  apply (abs_sum_le_sum_abs ..).trans
  refine sum_le_sum fun i _ => ?_
  simpa only [neg_div,neg_mul] using hy i
end
end PolarHeat.Face
