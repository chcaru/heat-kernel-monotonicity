/-
On bounded complex matrix sets a coarse exponential bound near
time zero suffices. The dimension-dependent prefactors are absorbed
by the diagonal estimate.
-/
import AnalyticMix.FieldMass
import MatrixHeat.Rapid

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.AnalyticMix
noncomputable section

open Turns Weyl MatrixHeat

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {M : Mat n}

theorem field_comparison (hn : 0 < n) (ht : 0 < t) (ht' : t ≤ 1)
    {B : ℝ} (hb : gauge M * n ≤ B) {C : ℝ}
    (hc : ∀ i : Fin n, MatrixHeat.factor n i.val t 1 B * factorials n ≤ C) :
    ‖field hn t M‖ ≤ C * density (t/2) (1:SU n) := by
  have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  rw [MatrixHeat.field,MatrixHeat.kernel,norm_div,Complex.norm_natCast,div_le_iff₀ hf]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ i : Fin n, C * (Weyl.sector (t/2) (0:Vec n) i.val).re :=
      Finset.sum_le_sum (fun i _ => part_mass hn ht ht' hb _ (hc i))
    _ = _ := by rw [← mul_sum,total_mass hn (half_pos ht)]; ring

theorem rough_bound (hn : 0 < n) (B : ℝ) :
    ∃ C : ℝ, ∀ t ∈ Set.Ioc (0:ℝ) 1, ∀ M : Mat n, gauge M * n ≤ B →
      ‖field hn t M‖ ≤ exp (2*((n:ℝ)*B)^2/t) * (C*density (t/2) (1:SU n)) := by
  let H := fun i : Fin n => |((i.val:ℤ):ℝ)^2/n + rhoSq n|
  let R := ∑ i, H i
  refine ⟨n.factorial * exp R * factorials n,fun t ht M hm => ?_⟩
  rw [← mul_assoc]
  apply field_comparison hn ht.1 ht.2 hm
  intro i
  have hx : H i ≤ R := single_le_sum (f := H) (fun _ _ => abs_nonneg _) (mem_univ i)
  rw [MatrixHeat.factor,costLoss,one_mul,exp_add]
  calc
    _ ≤ (n.factorial:ℝ) * (exp (2*((n:ℝ)*B)^2/t) * exp R) * factorials n := by
      have hf := factorials_pos n
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr hx) (exp_pos _).le)
        (Nat.cast_nonneg _)) hf.le
    _ = _ := by ring

theorem absorb (hn : 0 < n) (C : ℝ) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), C*density (t/2) (1:SU n) ≤ exp (2/t) := by
  have hh := ((damped_diagonal hn 0 zero_lt_one).comp half_time).const_mul C
  rw [mul_zero] at hh
  filter_upwards [self_mem_nhdsWithin,hh.eventually (gt_mem_nhds zero_lt_one)] with t ht he
  have ht' := half_pos (Set.mem_Ioi.mp ht)
  simp only [Function.comp_apply,pow_zero,div_one,← mul_assoc] at he
  rw [← lt_div_iff₀ (exp_pos _),one_div,← exp_neg] at he
  refine he.le.trans (exp_le_exp.mpr ?_)
  rw [show 1 / (t/2) = 2/t by ring]
  linarith [mul_pos (frameCost_pos n) ht']

theorem field_growth (hn : 0 < n) (B : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ M : Mat n, gauge M * n ≤ B →
      ‖field hn t M‖ ≤ exp (A/t) := by
  obtain ⟨C,hc⟩ := rough_bound hn B
  refine ⟨2*((n:ℝ)*B)^2 + 2,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,absorb hn C,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with t ht he h1
  intro M hm
  rw [add_div,exp_add]
  exact (hc t ⟨ht,le_of_lt h1⟩ M hm).trans (mul_le_mul_of_nonneg_left he (exp_pos _).le)

end
end HeatKernel.FirstFoot.AnalyticMix
