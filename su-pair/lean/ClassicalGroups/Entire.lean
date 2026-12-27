/-
A uniform bound for the multilinear forms of the Newton polynomials.
A scalar series with infinite radius gives entire divided differences.
-/
import ClassicalGroups.Newton

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

variable {r : ℕ}

abbrev Coord (r : ℕ) := Fin r → ℝ

theorem basis_form (j : Fin r) (k : ℕ) :
    ∃ p : Coord r [×k]→L[ℝ] ℝ, ‖p‖ ≤ (r:ℝ)^k ∧
      ∀ x : Coord r, p (fun _ => x) = basis x (k + j.val) j := by
  induction r generalizing k with
  | zero => exact Fin.elim0 j
  | succ r ir =>
    induction k with
    | zero =>
      refine ⟨(continuousMultilinearCurryFin0 ℝ (Coord (r+1)) ℝ).symm 1,?_,?_⟩
      · rw [LinearIsometryEquiv.norm_map,norm_one,pow_zero]
      · intro x
        rw [zero_add,basis_diag]
        rfl
    | succ k ik =>
      obtain ⟨p,hp,ep⟩ := ik
      let ℓ : Coord (r+1) →L[ℝ] ℝ := ContinuousLinearMap.proj 0
      have hl : ‖ℓ‖ ≤ 1 :=
        ℓ.opNorm_le_bound zero_le_one fun x => by rw [one_mul]; exact norm_le_pi_norm x 0
      let q : Coord (r+1) [×k+1]→L[ℝ] ℝ := (ℓ.smulRight p).uncurryLeft
      have hq : ‖q‖ ≤ ((r:ℝ)+1)^k := by
        unfold q
        rw [ContinuousLinearMap.uncurryLeft_norm,ContinuousLinearMap.norm_smulRight_apply]
        simpa using mul_le_mul hl hp (norm_nonneg _) zero_le_one
      have eq (x : Coord (r+1)) : q (fun _ => x) = x 0 * basis x (k+j.val) j := by
        change x 0 * p (fun _ => x) = _
        rw [ep]
      cases j using Fin.cases with
      | zero =>
        refine ⟨q,hq.trans ?_,?_⟩
        · rw [Nat.cast_succ,pow_succ]
          exact le_mul_of_one_le_right (by positivity) (by simp)
        · intro x
          simp only [eq,Fin.val_zero,Nat.add_zero,basis_zero,pow_succ']
      | succ j =>
        obtain ⟨u,hu,eu⟩ := ir j (k+1)
        let l : Coord (r+1) →L[ℝ] Coord r :=
          ContinuousLinearMap.pi fun i => ContinuousLinearMap.proj i.succ
        have hl' : ‖l‖ ≤ 1 := by
          apply l.opNorm_le_bound zero_le_one
          intro x
          rw [one_mul]
          exact (pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => norm_le_pi_norm x i.succ
        let v : Coord (r+1) [×k+1]→L[ℝ] ℝ := u.compContinuousLinearMap fun _ => l
        have hv : ‖v‖ ≤ (r:ℝ)^(k+1) := by
          refine (u.norm_compContinuousLinearMap_le (fun _ => l)).trans ?_
          refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans hu
          exact prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hl'
        refine ⟨q + v,(norm_add_le ..).trans ((add_le_add hq hv).trans ?_),?_⟩
        · rw [Nat.cast_succ,pow_succ,pow_succ]
          nlinarith [mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (by positivity) (show (r:ℝ) ≤ r+1 by linarith) k)
            (Nat.cast_nonneg (α := ℝ) r)]
        · intro x
          have ev : v (fun _ => x) = basis (Fin.tail x) (k+1+j.val) j := eu (Fin.tail x)
          change q (fun _ => x) + v (fun _ => x) = _
          rw [eq,ev,Fin.val_succ,
            show k+1+(j.val+1) = k+1+j.val+1 by omega, basis_step]
          rw [show k+1+j.val = k+(j.val+1) by omega]


def Rapid (a : ℕ → ℝ) := ∀ B : ℝ, 0 ≤ B → Summable fun k => B^k * ‖a k‖

def divided (a : ℕ → ℝ) (x : Coord r) (j : Fin r) := ∑' k, basis x k j * a k

variable {a : ℕ → ℝ}

theorem Rapid.divided_sum (ha : Rapid a) (x : Coord r) (j : Fin r) :
    Summable fun k => basis x k j * a k := by
  apply Summable.of_norm_bounded (ha (‖x‖+1) (by positivity))
  intro k
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (basis_bound x (norm_nonneg x) (norm_le_pi_norm x) k j)
    (norm_nonneg _)

theorem Rapid.analytic (ha : Rapid a) (j : Fin r) (x : Coord r) :
    AnalyticAt ℝ (fun y => divided a y j) x := by
  choose p hp ep using basis_form j
  let f : FormalMultilinearSeries ℝ (Coord r) ℝ := fun k => a (k+j.val) • p k
  have hr : f.radius = ⊤ := by
    apply ENNReal.eq_top_of_forall_nnreal_le
    intro b
    apply FormalMultilinearSeries.le_radius_of_summable_norm
    let B := (r:ℝ)*b+1
    have hb : 1 ≤ B := le_add_of_nonneg_left (by positivity)
    apply Summable.of_nonneg_of_le (fun _ => by positivity) _
      ((summable_nat_add_iff j.val).mpr (ha B (zero_le_one.trans hb)))
    intro k
    simp only [f,norm_smul]
    calc
      _ ≤ ‖a (k+j.val)‖ * (r:ℝ)^k * (b:ℝ)^k := by gcongr; exact hp _
      _ = ((r:ℝ)*b)^k * ‖a (k+j.val)‖ := by rw [mul_pow]; ring
      _ ≤ B^(k+j.val) * ‖a (k+j.val)‖ := by
        gcongr
        exact (pow_le_pow_left₀ (by positivity) (show (r:ℝ)*b ≤ B by unfold B; linarith) k).trans
          (pow_le_pow_right₀ hb (by omega))
  have he : (fun y => divided a y j) = f.sum := by
    funext y
    rw [divided,← (ha.divided_sum y j).sum_add_tsum_nat_add j.val,
      sum_eq_zero (fun k hk => by rw [basis_vanish y (j := j) (mem_range.mp hk),zero_mul]),zero_add]
    apply tsum_congr
    intro k
    change _ = a (k+j.val) * p k (fun _ => y)
    rw [ep,mul_comm]
  rw [he]
  exact (f.hasFPowerSeriesOnBall (by rw [hr]; exact ENNReal.zero_lt_top)).analyticAt_of_mem
    (by rw [hr,Metric.mem_eball]; exact edist_lt_top ..)
end
end HeatKernel.ClassicalGroups
