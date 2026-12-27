/-
The repeated zero block converges to a diagonal table of positive factorials.
-/
import FirstFoot.EndPivot

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Terminal

open Gaussian Wronskians Laurent Contour Sampling

variable {v : ℝ}

theorem pivots (σ : ℕ) (h : |v| < 1) (r k : ℕ) :
    Fast (fun t => adjusted σ t (v*t) r k) (pivot r k) := by
  induction r using Nat.strong_induction_on generalizing k with
  | h r ih =>
    cases r with
    | zero =>
      simpa only [adjusted,pivot,Nat.factorial_zero,Nat.cast_one] using origin σ k h
    | succ r =>
      have hp := (ih r (by omega) (k-1)).scale k
      rw [forward] at hp
      have hd := (ih r (by omega) (k+1)).sub ((ih (r-1) (by omega) k).scale r)
      rw [backward,sub_self] at hd
      have hh := hp.sub (hd.multiply.scale 2)
      rw [mul_zero,sub_zero] at hh
      convert hh using 1
      funext t
      simp only [adjusted_succ,Pi.add_apply,Pi.smul_apply,lowering,LinearMap.coe_mk,
        AddHom.coe_mk,act,smul_eq_mul]
      ring

theorem common_expand {m : ℕ} (σ : ℕ) (w : Orders (m+1)) (t x : ℝ) :
    minorAt w (common (m+1) σ) t x = ∑ j,
      (-1:ℝ)^j.val * adjusted σ t x m (w j) * minorAt (w ∘ j.succAbove) (common m σ) t x := by
  rw [extend_common,minorAt,table_prepend]
  let L : (ℕ → ℝ) →ₗ[ℝ] Vec (m+1) :=
    { toFun := fun v => v ∘ w
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Q := table w (common m σ) t x
  have he : det (head (column σ 0 t x m ∘ w) Q) =
      det (head (adjusted σ t x m ∘ w) Q) := by
    apply eliminate σ t x m ((functional Q).comp L)
    intro i hi
    obtain ⟨j,hj⟩ := common_lower m σ i hi
    have hh : L (column σ 0 t x i) = Q j := by funext k; exact (hj _ _ _).symm
    rw [LinearMap.comp_apply,hh]
    exact functional_zero _ _
  rw [he,det,Matrix.det_succ_row_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.of_apply,first]
  rfl

end Terminal

end
end HeatKernel.FirstFoot
