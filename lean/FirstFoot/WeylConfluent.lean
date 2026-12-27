/-
Apply the Newton basis to the descending staircase. Each column j
uses the number of its later collisions, including translates by integers.
-/
import FirstFoot.WeylBasis
import FirstFoot.WeylPhase

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot.Weyl
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling

variable {n : ℕ} {T : ℝ} {u : Vec n}

def staircase (n : ℕ) : Fin n → ℤ := fun i => consecutive n i

def rowPoly (u : Vec n) (i : Fin n) (x : ℝ) := ∏ l ∈ Ioi i, (zeta x - zeta (u l))

def multiplicity (u : Vec n) (i j : Fin n) :=
  ∑ l ∈ Ioi i, if wall (u j-u l) then 1 else 0

theorem zeta_power (x : ℝ) (k : ℕ) : zeta x ^ k = oscillation k x := by
  simp only [zeta,oscillation,freq,← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem row_expansion (u : Vec n) (i : Fin n) :
    rowPoly u i = fun x => ∑ k,
      basis (zeta ∘ u) i k * oscillation (staircase n k) x := by
  funext x
  simp only [staircase,← zeta_power]
  exact (poly_eval (zeta ∘ u) i (zeta x)).symm

theorem osc_smooth (h : ℤ) (r : ℕ) (x : ℝ) : ContDiffAt ℝ r (oscillation h) x := by
  have he : ContDiffAt ℝ r (fun y : ℝ => (y:ℂ)) x := Complex.ofRealCLM.contDiff.contDiffAt
  unfold oscillation
  fun_prop

theorem row_transform (u : Vec n) (i j : Fin n) :
    (basis (zeta ∘ u) * jets u (staircase n)) i j =
    iteratedDeriv (orders u j) (rowPoly u i) (u j) := by
  have hc (k : Fin n) (_ : k ∈ univ) : ContDiffAt ℝ (orders u j)
      (fun x => basis (zeta ∘ u) i k * oscillation (staircase n k) x) (u j) :=
    contDiffAt_const.mul (osc_smooth _ _ _)
  rw [row_expansion,iteratedDeriv_fun_sum hc,Matrix.mul_apply]
  refine sum_congr rfl fun k _ => ?_
  rw [iteratedDeriv_const_mul _ (osc_smooth (staircase n k) (orders u j) (u j)),osc_iter]
  rfl

theorem row_initial (u : Vec n) (i j : Fin n) :
    Initial (rowPoly u i) (u j) (multiplicity u i j) (∏ l ∈ Ioi i, diffFactor (u j) (u l)) :=
  Initial.prod (Ioi i) (f := fun l x => zeta x - zeta (u l))
    (fun l _ => difference_initial (u j) (u l))

theorem order_diag (u : Vec n) (j : Fin n) : multiplicity u j j = orders u j := by
  have he : Ioi j = univ.filter fun i => j < i := by ext; simp
  simp only [multiplicity,he,sum_filter,orders,ite_and]

theorem order_off (u : Vec n) {i j : Fin n} (h : i < j) :
    orders u j < multiplicity u i j := by
  let f := fun l => if wall (u j-u l) then (1:ℕ) else 0
  have hs : insert j (Ioi j) ⊆ Ioi i := by
    intro l hl
    rcases mem_insert.mp hl with rfl|hh
    · exact mem_Ioi.mpr h
    exact mem_Ioi.mpr (h.trans (mem_Ioi.mp hh))
  have he := sum_le_sum_of_subset_of_nonneg (f := f) hs (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simp),show f j = 1 by simp [f,wall_zero]] at he
  rw [← order_diag]
  exact lt_of_lt_of_le (lt_add_of_pos_left _ zero_lt_one) he

theorem confluent (u : Vec n) :
    (jets u (staircase n)).det =
      ∏ i, ((orders u i).factorial:ℂ) * ∏ l ∈ Ioi i, diffFactor (u i) (u l) := by
  rw [← one_mul (jets _ _).det,← det_basis (zeta ∘ u),← Matrix.det_mul,
    Matrix.det_of_lowerTriangular _]
  · refine prod_congr rfl fun i _ => ?_
    rw [row_transform]
    have ht := (row_initial u i i).top
    rwa [order_diag] at ht
  intro i j hij
  rw [row_transform]
  exact (row_initial u i j).lower _ (order_off u hij)

end
end HeatKernel.FirstFoot.Weyl
