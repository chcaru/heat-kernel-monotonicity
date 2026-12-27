/-
A polynomial quotient for every ordinary alternant on trace-zero
turns. Its determinant is defined and continuous even at collisions.
-/
import FirstFoot.WeylNewton

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {t : ℝ} {u : Vec n}

open Turns (Mat)

def height (m : Fin n → ℤ) := univ.sup fun i => (m i).natAbs

def exponentAt (m : Fin n → ℤ) (i : Fin n) := (height m + m i).toNat

def lastNode (hn : 0 < n) : Fin n := ⟨n-1,by omega⟩

def table (hn : 0 < n) (m : Fin n → ℤ) (u : Vec n) : Mat n :=
  Matrix.of fun i j => (stepMatrix u ^ exponentAt m i) (lastNode hn) j

def polynomial (hn : 0 < n) (m : Fin n → ℤ) (u : Vec n) := (table hn m u).det

theorem height_ge (m : Fin n → ℤ) (i : Fin n) : (m i).natAbs ≤ height m :=
  le_sup (f := fun j => (m j).natAbs) (mem_univ _)

theorem exponent_le (m : Fin n → ℤ) (i : Fin n) : exponentAt m i ≤ 2 * height m := by
  have := height_ge m i
  unfold exponentAt
  omega

theorem exponent_cast (m : Fin n → ℤ) (i : Fin n) : (exponentAt m i:ℤ) = height m + m i := by
  have := height_ge m i
  unfold exponentAt
  omega

theorem last_nodes (hn : 0 < n) (u : Vec n) (j : Fin n) : nodes u (lastNode hn) j = 1 := by
  have h : Ioi (lastNode hn) = ∅ := by
    ext l
    simp only [mem_Ioi,notMem_empty,iff_false,Fin.lt_def,lastNode]
    omega
  simp [nodes,h]

theorem uniform_phase (hu : ∑ i, u i = 0) (k : ℤ) :
    ∏ j, oscillation k (u j) = 1 := by
  simp only [oscillation,← Complex.exp_sum,← mul_sum,← Complex.ofReal_sum,hu,
    Complex.ofReal_zero,mul_zero,Complex.exp_zero]

theorem table_nodes (hn : 0 < n) (m : Fin n → ℤ) (u : Vec n) :
    table hn m u * nodes u = Matrix.of fun i j =>
      oscillation (height m) (u j) * oscillation (m i) (u j) := by
  ext i j : 1
  rw [Matrix.of_apply]
  have he : (table hn m u * nodes u) i j =
      (stepMatrix u ^ exponentAt m i * nodes u) (lastNode hn) j := by
    simp only [table,Matrix.mul_apply,Matrix.of_apply]
  rw [he,step_row,last_nodes,mul_one,zeta_power,exponent_cast,osc_add]

theorem polynomial_clear (hn : 0 < n) (hu : ∑ i, u i = 0) (m : Fin n → ℤ) :
    polynomial hn m u * delta u = alternant m u := by
  rw [polynomial,← nodes_det,← Matrix.det_mul,table_nodes]
  have he := Matrix.det_mul_row (fun j => oscillation (height m) (u j))
    (Matrix.of fun i j => oscillation (m i) (u j))
  rw [uniform_phase hu,one_mul] at he
  exact he

end
end HeatKernel.FirstFoot.Weyl
