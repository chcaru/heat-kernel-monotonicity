/-
Triangular conversion of spatial endpoint data to spectral time jets.
The same conversion works for every frequency tuple.
-/
import ClassicalGroups.Endpoint
import ClassicalGroups.Radial

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Family

variable (G : Family)

variable {r : ℕ}

theorem endpoint_repr (d : ℕ) : ∃ w : ℕ → ℝ, ∀ j,
    G.mode j 1 * (-G.rate j)^d =
    ∑ n ∈ range (d+1), G.endpoint j n * w n := by
  induction d with
  | zero =>
    exact ⟨fun _ => 1, fun j => by simp [endpoint_zero]⟩
  | succ d ih =>
    obtain ⟨w,hw⟩ := ih
    let a := fun n => if n = d+1 then (0:ℝ) else -G.rate n * w n
    let b := fun n => if n = 0 then (0:ℝ) else -G.gap (n-1) * w (n-1)
    refine ⟨fun n => a n + b n, fun j => ?_⟩
    simp only [mul_add,sum_add_distrib]
    rw [pow_succ,← mul_assoc,hw,Finset.sum_mul,
      sum_range_succ (fun n => G.endpoint j n * a n) (d+1),
      sum_range_succ' (fun n => G.endpoint j n * b n) (d+1)]
    simp only [a,b,ite_true,mul_zero,add_zero, Nat.succ_ne_zero,if_false,Nat.add_sub_cancel]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun n hn => ?_
    simp only [if_neg (mem_range.mp hn).ne]
    linear_combination w n * G.endpoint_step j n

def baseCoeff (r : ℕ) := ∏ i : Fin r, G.coeff i i * G.scale i

def norms (r : ℕ) := ∏ i : Fin r, G.mode i 1

def endpointDet (K : Fin r → ℕ) := (Matrix.of fun i j : Fin r => G.endpoint (K i) j).det

def timeDet (K : Fin r → ℕ) :=
  (Matrix.of fun i j : Fin r => G.mode (K i) 1 * (-G.rate (K i))^j.rev.val).det

theorem endpoint_base (r : ℕ) : G.endpointDet (@Fin.val r) = G.baseCoeff r := by
  rw [endpointDet, Matrix.det_of_lowerTriangular]
  · exact prod_congr rfl fun i _ => G.endpoint_diag i
  · exact fun _ _ h => G.endpoint_vanish h

theorem conversion (K : Fin r → ℕ) :
    G.timeDet K * G.baseCoeff r = G.timeDet (@Fin.val r) * G.endpointDet K := by
  choose w hw using G.endpoint_repr
  let D := Matrix.of fun i j : Fin r => if i.val ≤ j.rev.val then w j.rev.val i else (0:ℝ)
  have h (L : Fin r → ℕ) : G.timeDet L = G.endpointDet L * D.det := by
    rw [timeDet,endpointDet,← Matrix.det_mul]
    congr 1
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply,hw,D,mul_ite,mul_zero]
    rw [Fin.sum_univ_eq_sum_range (fun n => if n ≤ j.rev.val then
      G.endpoint (L i) n * w j.rev.val n else (0:ℝ)) r,← sum_filter]
    congr 1
    ext n
    simp only [mem_range,mem_filter]
    have := j.rev.isLt
    omega
  rw [h,h,endpoint_base]
  ring


theorem baseCoeff_pos (r : ℕ) : 0 < G.baseCoeff r :=
  prod_pos fun i _ => mul_pos (G.coeff_pos i) (G.scale_pos i)

theorem norms_pos (r : ℕ) : 0 < G.norms r :=
  prod_pos fun i _ => G.mode_pole_pos i

theorem time_underlying (K : Fin r → ℕ) :
    G.timeDet K = (∏ i, G.mode (K i) 1) * (Matrix.of fun i j : Fin r =>
      (-G.rate (K i))^j.rev.val).det :=
  Matrix.det_mul_column (fun i => G.mode (K i) 1) _

theorem time_base (r : ℕ) :
    G.timeDet (@Fin.val r) * G.baseCoeff r = G.norms r * G.ground r := by
  rw [time_underlying,baseCoeff,prod_mul_distrib,ground,leading_factor]
  have h : (Matrix.of fun i j : Fin r => (-G.rate i)^j.rev.val) =
      (Matrix.vandermonde fun i : Fin r => -G.rate i).submatrix id Fin.revPerm := by
    ext i j
    rfl
  rw [h,norms]
  ring

def mass (r : ℕ) := (r.factorial:ℝ) * G.norms r / G.baseCoeff r ^ 2

theorem mass_pos (r : ℕ) : 0 < G.mass r :=
  div_pos (mul_pos (by positivity) (G.norms_pos r)) (pow_pos (G.baseCoeff_pos r) _)

theorem time_mass (K : Fin r → ℕ) :
    (r.factorial:ℝ) * G.timeDet K = G.mass r * G.ground r * G.endpointDet K := by
  rw [mass]
  have h := G.baseCoeff_pos r
  field_simp
  linear_combination
    G.baseCoeff r * G.conversion K + G.endpointDet K * G.time_base r
end Family
end
end HeatKernel.ClassicalGroups
