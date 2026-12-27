/-
Permute the frequency vector and sum. The two alternating factors
are the descending Vandermonde and the confluent character numerator.
-/
import FirstFoot.WeylCoefficients
import FirstFoot.LatPermute
import Mathlib.Data.Fintype.Perm

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {T : ℝ} {u : Vec n}

open Complex (I)

def squares (m : Fin n → ℤ) : ℝ := ∑ i, (m i:ℝ)^2

def vandermonde (m : Fin n → ℤ) : ℂ :=
  (Matrix.of fun i j => (m j:ℂ)^(consecutive n i)).det

def jets (u : Vec n) (m : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (freq (m i))^(orders u j) * oscillation (m i) (u j)

def leading (n : ℕ) : ℂ := (-(2*π*I))^degree n

def product (T : ℝ) (m : Fin n → ℤ) : ℂ :=
  leading n * (exp (-(π^2/T)*squares m):ℂ) * vandermonde m

def orbit (T : ℝ) (u : Vec n) (m : Fin n → ℤ) : ℂ :=
  ∑ p : Equiv.Perm (Fin n), mode T u (m ∘ p)

theorem split_entry (T : ℝ) (u : Vec n) (m : Fin n → ℤ) (i j : Fin n) :
    DualHeat.term 0 (orders u j) (consecutive n i) (u j) T 0 (m j) =
      ((exp (-(π^2/T)*(m j:ℝ)^2):ℂ) * jets u m j j) *
      ((-(2*π*I))^(consecutive n i) * (m j:ℂ)^(consecutive n i)) := by
  simp only [DualHeat.term,jets,Matrix.of_apply,oscillation,xi_zero,DualHeat.bell,
    DualHeat.freq,Nat.cast_zero,zero_div,sub_zero,freq,← neg_mul]
  ring

theorem mode_formula (T : ℝ) (u : Vec n) (m : Fin n → ℤ) :
    mode T u m = product T m * ∏ j, jets u m j j := by
  unfold mode
  simp_rw [split_entry]
  have hrow := Matrix.det_mul_row (fun j => (exp (-(π^2/T)*(m j:ℝ)^2):ℂ) * jets u m j j)
    (Matrix.of fun i j => (-(2*π*I))^(consecutive n i) * (m j:ℂ)^(consecutive n i))
  have hcol := Matrix.det_mul_column (fun i => (-(2*π*I))^(consecutive n i))
    (Matrix.of fun i j => (m j:ℂ)^(consecutive n i))
  simp only [Matrix.of_apply] at hrow hcol
  rw [hrow,hcol,prod_mul_distrib,prod_pow_eq_pow_sum,degree_sum,← Complex.ofReal_prod,
    ← exp_sum,← mul_sum]
  unfold product squares leading vandermonde
  ring

theorem product_perm (T : ℝ) (m : Fin n → ℤ) (p : Equiv.Perm (Fin n)) :
    product T (m ∘ p) = ((Equiv.Perm.sign p:ℤ):ℂ) * product T m := by
  have hs : squares (m ∘ p) = squares m := Equiv.sum_comp p (fun i => (m i:ℝ)^2)
  have hv : vandermonde (m ∘ p) = ((Equiv.Perm.sign p:ℤ):ℂ) * vandermonde m :=
    Matrix.det_permute' p (Matrix.of fun i j => (m j:ℂ)^(consecutive n i))
  rw [product,product,hs,hv,mul_left_comm]

theorem orbit_formula (T : ℝ) (u : Vec n) (m : Fin n → ℤ) :
    orbit T u m = product T m * (jets u m).det := by
  rw [orbit,Matrix.det_apply',mul_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [mode_formula,product_perm]
  change _ * ∏ j, jets u m (p j) j = _
  ring

theorem orbit_sum (ht : 0 < T) (u : Vec n) (h : ℤ) :
    HasSum (fun m : Fiber n h => orbit T u m.val) ((n.factorial:ℂ) * slice T u h) := by
  have hp (p : Equiv.Perm (Fin n)) (_ : p ∈ univ) :
      HasSum (fun m : Fiber n h => mode T u (m.val ∘ p)) (slice T u h) :=
    (permute p h).hasSum_iff.mpr (mode_summable ht u h).hasSum
  simpa only [orbit,sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul]
    using hasSum_sum hp

end
end HeatKernel.FirstFoot.Weyl
