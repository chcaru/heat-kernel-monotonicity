/-
The SO(6) antipodal series in the defining trace normalization.
-/
import ClassicalGroups.Hankel

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Six

open Family

abbrev Modes := Fin 3 → ℤ

def weight (z : Modes) :=
  ((z 1:ℝ)^2 - (z 0:ℝ)^2) * ((z 2:ℝ)^2 - (z 0:ℝ)^2) * ((z 2:ℝ)^2 - (z 1:ℝ)^2)

def energy3 (z : Modes) := (z 0:ℝ)^2 + (z 1:ℝ)^2 + (z 2:ℝ)^2

def heatTerm (t : ℝ) (z : Modes) := -(∏ i, parity (z i)) * (weight z)^2 *
  exp (-t * (energy3 z - 5)) / 3456

theorem w_det (z : Modes) : (Matrix.of (powers ∘ z)).det = -(4/3) * weight z := by
  norm_num [Matrix.det_fin_three,powers,column,weight,Matrix.cons_val_two,Matrix.tail_cons]
  ring

theorem a_det (t : ℝ) (z : Modes) :
    (Matrix.of (jetRow t ∘ z)).det =
      ((∏ i, parity (z i)) * exp (-t * energy3 z)) * weight z := by
  let W := Matrix.of fun i j : Fin 3 => (-(z i:ℝ)^2)^j.rev.val
  rw [show (Matrix.of (jetRow t ∘ z)) = Matrix.of
    (fun i j => fourier t (z i) * W i j) from rfl,Matrix.det_mul_column]
  congr 1
  · simp only [fourier,prod_mul_distrib,Fin.prod_univ_three,← exp_add]
    unfold energy3
    ring_nf
  · norm_num [W,Fin.rev,Matrix.det_fin_three,weight]
    ring

theorem ground6 : evenSO.ground 3 = 768 := by
  norm_num [ground,leading,rates,coeff_diag,cutoff_diag,Family.scale,shift,alpha,
    Fin.prod_univ_three,Matrix.det_fin_three,Fin.rev,prod_range_succ,Nat.choose]

theorem factor6 (t : ℝ) : evenSO.factor 3 t = exp (5*t)/768 := by
  norm_num [factor,ground6,energy,rates,Fin.sum_univ_three]

theorem jet_term (t : ℝ) (z : Modes) : heatTerm t z = evenSO.factor 3 t / 6 *
    ((Matrix.of (powers ∘ z)).det * (Matrix.of (jetRow t ∘ z)).det) := by
  rw [heatTerm,w_det,a_det,factor6,show -t * (energy3 z - 5) = 5*t + (-t)*energy3 z by ring,exp_add]
  ring

theorem series {t : ℝ} (ht : 0 < t) :
    HasSum (heatTerm t) (evenSO.radial t (0 : Coord 3)) := by
  have h := (binet_sum (harmonics_sum ht)).mul_left (evenSO.factor 3 t /6)
  rw [antipode_formula,show evenSO.factor 3 t * (harmonics t).det =
    evenSO.factor 3 t / 6 * ((Nat.factorial 3:ℝ) * (harmonics t).det) by
      norm_num [Nat.factorial]; ring]
  exact h.congr_fun (jet_term t)
end Six
end
end HeatKernel.ClassicalGroups
