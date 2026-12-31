/-
Polynomial growth of jets survives contraction against a fixed smooth field.
-/
import PolarHeat.JetGrowthComposition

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

theorem Growth.apply {L : ℝ → Y → E → F →L[ℝ] G} (k : Growth U L)
    (ho : IsOpen U) {v : E → F} (hv : ContDiffOn ℝ ∞ v U) :
    Growth U (fun t y z => L t y z (v z)) := by
  refine ⟨fun t ht y => (k.smooth t ht y).clm_apply hv,?_⟩
  intro n P hP hS
  obtain ⟨B,hB,hb⟩ := jet_bound hv ho n hP hS
  obtain ⟨m,C,hC,hk⟩ := k.finite ho n hP hS
  have hp : 0 < B := lt_of_lt_of_le one_pos hB
  let A := ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * B
  have ha : 0 ≤ A := Finset.sum_nonneg (fun _ _ => by positivity)
  refine ⟨m,(A+1)*C,by positivity,?_⟩
  intro t ht y x hx
  rw [← iteratedFDerivWithin_of_isOpen _ ho (hS hx),← le_div_iff₀' (pow_pos ht.1 _),
      mul_div_assoc]
  refine (norm_iteratedFDerivWithin_clm_apply (k.smooth t ht.1 y) hv ho.uniqueDiffOn
    (hS hx) (WithTop.coe_le_coe.mpr le_top)).trans (le_trans ?_
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (div_nonneg hC.le
        (pow_pos ht.1 _).le)))
  unfold A
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [mul_right_comm]
  exact mul_le_mul (mul_le_mul_of_nonneg_left
    (hb _ (Nat.sub_le _ _) x hx) (by positivity))
      (hk t ht y x hx i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))) (by positivity) (by positivity)

end Stencil
end
end PolarHeat.Geometry
