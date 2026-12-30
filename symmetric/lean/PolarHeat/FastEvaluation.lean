/-
Evaluate a family of linear maps with Gaussian jet bounds on a fixed smooth vector field.
-/
import PolarHeat.FastComposition

open Filter Metric
open scoped ContDiff Topology unitInterval RealInnerProductSpace

namespace PolarHeat.Geometry
noncomputable section

open Real

namespace Stencil
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Y : Type}
    {U P Q : Set E} {D : Y → E → ℝ} {K : ℝ → Y → E → F}
    {t δ M : ℝ}

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {V : Set G}
    {n : ℕ}

theorem Fast.apply {L : ℝ → Y → E → F →L[ℝ] G} (k : Fast U D L)
    (ho : IsOpen U) {v : E → F} (hv : ContDiffOn ℝ ∞ v U) :
    Fast U D (fun t y z => L t y z (v z)) := by
  refine ⟨fun t ht y => (k.smooth t ht y).clm_apply hv,?_⟩
  intro n P hP hS δ hd
  obtain ⟨B,hB,hb⟩ := jet_bound hv ho n hP hS
  filter_upwards [self_mem_nhdsWithin,k.finite ho n hP hS (half_pos hd),
    fixed hd (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * B)]
    with t ht hk hc y x hx
  have hj : 0 < t := ht
  rw [←iteratedFDerivWithin_of_isOpen _ ho (hS hx)]
  refine (norm_iteratedFDerivWithin_clm_apply (k.smooth t hj y) hv ho.uniqueDiffOn
    (hS hx) (WithTop.coe_le_coe.mpr le_top)).trans (le_trans ?_ (hc _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_right_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (hb _ (Nat.sub_le _ _) x hx) (by positivity))
      (hk y x hx i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (by positivity) (by positivity)
end Stencil
end
end PolarHeat.Geometry
