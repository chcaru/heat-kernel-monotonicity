/-
Combining orthogonal factors inside the given ambient space.
Neither summand needs to have full rank.
-/
import PolarHeat.Checkerboard
import PolarHeat.Factor

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable {L S T : Submodule ℤ V} [DiscreteTopology L] {s : ℝ}

lemma Split.radial (h : Split L S T) (hs : 0 < s)
    (hS : Radial S (theta S s)) (hT : Radial T (theta T s)) :
    Radial L (theta L s) := by
  haveI : DiscreteTopology S := discrete_subperiod h.le
  haveI : DiscreteTopology T := discrete_subperiod h.symm.le
  intro x hx
  let W := Submodule.span ℝ (S : Set V)
  let y := W.starProjection x
  let z := x - y
  have hw : ∀ w ∈ S, w ∈ W := fun _ he => Submodule.subset_span he
  have hy : y ∈ W := W.starProjection_apply_mem x
  have hz : z ∈ Wᗮ := Submodule.sub_starProjection_mem_orthogonal x
  have hy' : Orth y T := by
    intro w hwt
    have e : W ≤ (ℝ ∙ w)ᗮ := by
      refine Submodule.span_le.mpr fun u hu => Submodule.mem_orthogonal_singleton_iff_inner_left.mpr ?_
      exact h.ortho _ hu _ hwt
    exact Submodule.mem_orthogonal_singleton_iff_inner_left.mp (e hy)
  have hz' : Orth z S := fun w hws => (W.mem_orthogonal' _).mp hz w (hw w hws)
  have hyz : ⟪y,z⟫ = 0 := (W.mem_orthogonal _).mp hz _ hy
  have hcy : InCell S y := project_cell hw (cell_iff.mpr fun w hw' => cell_iff.mp hx w (h.le hw'))
  have hcz : InCell T z := by
    apply cell_iff.mpr
    intro w hwt
    rw [show z = x - y from rfl, inner_sub_left, hy' w hwt, sub_zero]
    exact cell_iff.mp hx w (h.symm.le hwt)
  have hf (t : ℝ) : theta L s (t • x) = theta S s (t • y) * theta T s (t • z) := by
    nth_rw 1 [show x = y+z by unfold z; abel]
    rw [smul_add]
    exact h.factor hs (fun w hw' => by rw [real_inner_smul_left, hy' w hw', mul_zero])
      (fun w hw' => by rw [real_inner_smul_left, hz' w hw', mul_zero])
      (by rw [real_inner_smul_left, real_inner_smul_right, hyz, mul_zero, mul_zero])
  intro a ha b hb hab
  dsimp only
  rw [hf, hf]
  exact mul_le_mul (hS y hcy ha hb hab) (hT z hcz ha hb hab)
    (theta_positive T hs _).le (theta_positive S hs _).le

omit [FiniteDimensional ℝ V] in
lemma empty_radial (hs : 0 < s) :
    Radial (⊥ : Submodule ℤ V) (theta ⊥ s) := by
  have h (x : V) : theta ⊥ s x = bell s x := by
    unfold theta
    rw [tsum_eq_single 0]
    · simp
    intro z hz
    exact (hz (Subtype.ext z.2)).elim
  intro x _ a ha b hb hab
  dsimp only
  rw [h, h, bell, bell, exp_le_exp, norm_smul, norm_smul, Real.norm_of_nonneg ha.1,
    Real.norm_of_nonneg hb.1]
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr hs.le)
  exact pow_le_pow_left₀ (mul_nonneg ha.1 (norm_nonneg _))
    (mul_le_mul_of_nonneg_right hab (norm_nonneg _)) _

theorem FlatList.radial (h : FlatList L) (hs : 0 < s) : Radial L (theta L s) := by
  haveI hd : DiscreteTopology L := inferInstance
  induction h with
  | empty => exact empty_radial hs
  | @cons L S T e block _ ih =>
    haveI : DiscreteTopology S := discrete_subperiod e.le
    haveI : DiscreteTopology T := discrete_subperiod e.symm.le
    exact e.radial hs (block.chamber.some.radial hs) (ih inferInstance)
end
end PolarHeat
