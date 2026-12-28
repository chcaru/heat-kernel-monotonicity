/-
Unfolding the even spectrum gives an absolutely convergent integer sum for the antipodal jets.
-/
import ClassicalGroups.Chebyshev

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Six

open Family

theorem int_even {f : ℤ → ℝ} {a : ℝ} (he : ∀ n, f (-n) = f n)
    (h : HasSum (fun j : ℕ => (if j = 0 then (1:ℝ) else 2) * f j) a) :
    HasSum f a := by
  have hp : HasSum (fun j : ℕ => f j) ((a+f 0)/2) := by
    apply ((h.add (hasSum_ite_eq (0:ℕ) (f 0))).div_const 2).congr_fun
    intro j
    by_cases hj : j = 0 <;> simp only [hj,↓reduceIte,Nat.cast_zero] <;> ring
  have hn : HasSum (fun j : ℕ => f (-j)) ((a+f 0)/2) := by simpa only [he] using hp
  simpa only [show (a+f 0)/2+(a+f 0)/2 - f 0 = a by ring] using HasSum.of_nat_of_neg hp hn

def harmonics (t : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun k i => evenSO.coefficients 3 t k.val i

def powers (m : ℤ) := column ((m:ℝ)^2)

theorem harmonics_sum {t : ℝ} (ht : 0 < t) (k i : Fin 3) :
    HasSum (fun m : ℤ => powers m k * jetRow t m i) (harmonics t k i) := by
  apply int_even (fun j => by simp [powers,jetRow,fourier,parity])
  refine ((evenSO.term_sum i.rev k ht).hasSum.mul_left (evenSO.scale k)).congr_fun ?_
  intro j
  rw [fold_jet]
  simp [powers]

theorem origin_basis {r : ℕ} (k : ℕ) (j : Fin r) (hk : k ≠ j.val) :
    basis (0 : Coord r) k j = 0 := by
  induction r generalizing k with
  | zero => exact Fin.elim0 j
  | succ r ih =>
    cases j using Fin.cases with
    | zero => simpa only [basis_zero,Pi.zero_apply] using (zero_pow hk : (0:ℝ)^k = 0)
    | succ j =>
      cases k with
      | zero => exact basis_vanish _ (by simp)
      | succ k =>
        rw [basis_step,Pi.zero_apply,zero_mul,zero_add]
        exact ih k j (by simpa using hk)

theorem origin_divided {r : ℕ} (a : ℕ → ℝ) (j : Fin r) : divided a (0 : Coord r) j = a j := by
  rw [divided,tsum_eq_single j.val (fun k h => by rw [origin_basis k j h,zero_mul]),
    basis_diag,one_mul]

theorem antipode_formula (t : ℝ) :
    evenSO.radial t (0 : Coord 3) = evenSO.factor 3 t * (harmonics t).det := by
  simp only [radial,synth,origin_divided,harmonics]
end Six
end
end HeatKernel.ClassicalGroups
