/-
Return to physical time and Haar density. The positive constant
and the ray are independent of the time above the chosen cutoff.
-/
import CommonRay.Selection

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ}

open Geometric
variable {d : ℕ} {a t : ℝ}

theorem density_ray (d : ℕ) (ha : 0 < a) (hat : a ≤ t) (y : ℝ)
    (hY : PathInGroup (generator (Radial.lift d y))) (r : ℝ) :
    density t (ray _ hY r) =
      trial d a (index hat) y r / factor (d+2) a t +
      (Weyl.kernel t (0:Vec (d+2))).re := by
  have ht := ha.trans_le hat
  have hf := (factor_pos (d+2) a t).ne'
  rw [trial,flat_difference (by omega) ha hat (trace_ray d y r),
    Weyl.heat_eq (by omega) ht (trace_ray d y r),Complex.ofReal_re,
    density_eq (by omega) ht,value_ray _ (Radial.trace_zero d y) hY,
    mul_div_cancel_left₀ _ hf,sub_add_cancel]

theorem lift_cost (d : ℕ) {y : ℝ} (hy : y < 1) :
    0 < cost (generator (Radial.lift d y)) := by
  have hc : Radial.center d y < 1 := by
    rw [Radial.center,div_lt_one (by positivity)]
    linarith [Nat.cast_nonneg (α := ℝ) d]
  let i : Fin (d+2) := Fin.succ (0:Fin (d+1))
  have hi : 0 < Radial.lift d y i := by
    simp only [i,Radial.lift,Fin.cons_succ,Fin.cons_zero]
    exact sub_pos.mpr hc
  rw [square_cost]
  exact mul_pos (by positivity)
    (sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,pow_pos hi _⟩)

def MatrixBound (n : ℕ) (a : ℝ) : Prop :=
  ∃ (X : Mat n) (hX : PathInGroup X), Tangent X ∧ Shortest X ∧ Minimizing X ∧
    0 < cost X ∧ ∃ b ∈ Set.Ioo (0:ℝ) 1, ∃ c : ℝ, 0 < c ∧
      ∀ t, a ≤ t → ∀ r ∈ Set.Icc b 1,
        c * exp (-(t-a)*gap n) < deriv (fun s => density t (ray X hX s)) r

theorem lifted (hd : 2 ≤ d) (ha : 0 < a) : MatrixBound (d+2) a := by
  obtain ⟨y,hy,b,hb,c,hc,hh⟩ := select_interval hd ha
  have hm : Radial.minimal (Radial.lift d y) := by
    simpa only [one_smul] using
      Radial.minimal_path d hy.1.le hy.2.le zero_le_one (le_refl (1:ℝ))
  obtain ⟨_,hY,_⟩ := one_parameter hm.1
  have hN : (0:ℝ) < ((d+2).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos (d+2)
  refine ⟨_,hY,⟨skew _,traceless.mpr hm.1⟩,log_bound hm,
    minimizing hm.1 (lift_width hy.1 hy.2),lift_cost d hy.2,b,hb,
    c/(d+2).factorial,div_pos hc hN,?_⟩
  intro t hat r hr
  have hd' := ((radial_deriv d ha (index hat) y r).div_const (factor (d+2) a t)).add_const
    (Weyl.kernel t (0:Vec (d+2))).re
  simp only [density_ray d ha hat y hY,hd'.deriv]
  have hf := div_lt_div_of_pos_right (hh r hr (index hat)) (factor_pos (d+2) a t)
  rw [show c / ((d+2).factorial:ℝ) * exp (-(t-a)*gap (d+2)) =
      c / factor (d+2) a t by rw [factor,neg_mul,exp_neg]; ring]
  exact hf

theorem matrix_bound (hn : 4 ≤ n) (ha : 0 < a) : MatrixBound n a := by
  rw [show n = n-2+2 by omega]
  exact lifted (by omega) ha

end
end HeatKernel.FirstFoot.CommonRay
