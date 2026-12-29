/-
Directional derivatives of the actual Gaussian periodization as
Dirichlet series in inverse time. Recover the centroid of each
distance shell by uniqueness after grouping equal squared distances.
-/
import PolarHeat.Factor
import PolarHeat.Rigidity

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

variable (L : Submodule ℤ V) [DiscreteTopology L]

def distanceSeries (q v : V) : HeatSeries L where
  rate z := ‖q - (z : V)‖ ^ 2
  coeff z := ⟪q - (z : V), v⟫
  nonneg _ := sq_nonneg _
  finite R := by simpa using finite_rate L zero_lt_one q R
  summable s hs := by
    refine Summable.of_norm_bounded ((moments L q 1 hs).mul_right ‖v‖) fun z => ?_
    rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_eq_abs, pow_one,
      neg_mul, neg_mul, mul_comm (‖q - (z : V)‖ ^ 2), mul_right_comm]
    exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (exp_pos _).le

lemma dtheta_series {s : ℝ} (hs : 0 < s) (q v : V) :
    dtheta L s q v = -2 * s * (distanceSeries L q v).value s := by
  rw [dtheta_apply L hs]
  congr 1
  apply tsum_congr
  intro z
  simp only [distanceSeries, bell, neg_mul, mul_comm (‖q - (z : V)‖ ^ 2)]

lemma distanceSeries_mass (q v : V) (d : ℝ) (E : Finset V)
    (h : ∀ z, z ∈ E ↔ z ∈ L ∧ ‖q - z‖ ^ 2 = d) :
    (distanceSeries L q v).mass d = ⟪∑ z ∈ E, (q - z), v⟫ := by
  let e : E ≃ ((distanceSeries L q v).rate ⁻¹' ({d} : Set ℝ)) :=
    { toFun := fun z => ⟨⟨z, ((h _).mp z.2).1⟩, ((h _).mp z.2).2⟩
      invFun := fun z => ⟨z.1, (h _).mpr ⟨z.1.2, z.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [HeatSeries.mass, ← e.tsum_eq, sum_inner, ← E.tsum_subtype]
  rfl

lemma contact_vanish {s : ℝ} (hs : 0 < s) (h : Radial L (theta L s))
    {q : V} (c : Contact L q) : dtheta L s q = 0 :=
  c.stationary (dtheta_continuous L hs)
    (fun x _ hz => h.normal (fun y _ hy => theta_period_sub L s y hy) (theta_deriv L hs x) hz)
end
end PolarHeat
