/-
For a locally Lipschitz vector field tangent on a mirror, its normal component is bounded by the distance to that mirror on every compact set.
-/
import PolarHeat.ChamberCutoffs

open Filter Metric Finset Real MeasureTheory Module
open scoped ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Chamber
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y v : V} {t u : ℝ} {w : Mirror V} {W : Finset (Mirror V)}

variable {A : V → V} {S : Set V}

def foot (w : Mirror V) (x : V) := x - (gap w x / ‖w.n‖ ^ 2) • w.n

lemma foot_on (w : Mirror V) (x : V) : ⟪w.n,foot w x⟫ = w.cut := by
  by_cases hn : w.n = 0
  · simp [hn,Mirror.cut]
  rw [foot,inner_sub_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn)),gap]
  ring

lemma normal_bound (hc : IsCompact S) (ha : LocallyLipschitz A)
    (hh : ∀ y, ⟪w.n,y⟫ = w.cut → ⟪w.n,A y⟫ = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ S, |⟪w.n,A x⟫| ≤ B * |gap w x| := by
  have hf : Continuous (foot w) := by unfold foot gap; fun_prop
  obtain ⟨K,hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (hc.union (hc.image hf)) ha.locallyLipschitzOn
  refine ⟨‖w.n‖*K*‖w.n‖/‖w.n‖^2,by positivity,fun x hx => ?_⟩
  have hb := hK.dist_le_mul x (Or.inl hx) (foot w x) (Or.inr ⟨x,hx,rfl⟩)
  rw [dist_eq_norm,dist_eq_norm,foot,sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_div,
    abs_of_nonneg (sq_nonneg ‖w.n‖)] at hb
  rw [← sub_zero ⟪w.n,A x⟫,← hh (foot w x) (foot_on w x),← inner_sub_right]
  exact (abs_real_inner_le_norm ..).trans
    ((mul_le_mul_of_nonneg_left hb (norm_nonneg _)).trans_eq (by ring))

end
end PolarHeat.Chamber
