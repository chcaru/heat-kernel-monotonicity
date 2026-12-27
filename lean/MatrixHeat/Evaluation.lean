/-
Unitary invariance of the ambient polynomials and their identification
with the confluent characters by finite differences.
-/
import MatrixHeat.Smooth
import FirstFoot.WeylSolution
import FirstFoot.TorusSource

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.MatrixHeat
noncomputable section

open Turns Weyl
open Wronskians
open scoped Matrix.Norms.L2Operator
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ} {u : Vec n} {t : ℝ}

theorem chi_conjugate (hn : 0 < n) (p : Fin n → ℤ) (M N : Mat n)
    (U : unitary (Mat n)) (h : M * (U : Mat n) = (U : Mat n) * N) :
    chi hn p M = chi hn p N := by
  have hm : M = M * (U:Mat n) * star (U:Mat n) := by rw [mul_assoc,U.property.2,mul_one]
  calc
    _ = chi hn p ((U:Mat n)*N*star (U:Mat n)) := congrArg _ (hm.trans (by rw [h]))
    _ = _ := by rw [chi_mul hn p _ (star (U:Mat n)),← mul_assoc,U.property.1,one_mul]

theorem chi_point (hn : 0 < n) (hu : ∑ i, u i = 0) (p : Fin n → ℤ) :
    chi hn p (point u) = character u p := by
  rw [character_ratio hu]
  apply (eq_div_iff (denominator_ne hu)).mpr
  have hc : Continuous (fun v => chi hn p (point v)) :=
    (chi_smooth hn p).continuous.comp point_cont
  refine tendsto_nhds_unique_of_eventuallyEq
    ((hc.continuousAt.tendsto.comp (slide_limit u)).mul (shifted_limit u (staircase n)))
    (shifted_limit u p) ?_
  filter_upwards [self_mem_nhdsWithin] with e h
  have he : e ≠ 0 := h
  apply mul_left_cancel₀ (pow_ne_zero (totalOrder u) (Complex.ofReal_ne_zero.mpr he))
  have ha := chi_clear hn p (slide_sum hn hu e)
  rw [Weyl.delta,slide_det,slide_det,mul_left_comm] at ha
  exact ha

theorem chi_coordinates (hn : 0 < n) (p : Fin n → ℤ) {M : Mat n}
    (h : Coordinates M u) : chi hn p M = character u p := by
  obtain ⟨hu,U,hU⟩ := h
  rw [chi_conjugate hn p _ _ U hU,chi_point hn hu]

theorem chi_id (hn : 0 < n) (p : Fin n → ℤ) : chi hn p 1 = dimension p := by
  have h : point (0:Vec n) = 1 := by
    simp [point,Function.comp_def,Turns.phase,Matrix.diagonal_one]
  rw [← h,chi_point hn (by simp),character_origin]

end
end HeatKernel.FirstFoot.MatrixHeat
