/-
Angular plane waves and the radial eigenvalue of the alternating
denominator. The sign and the constant use the explicit joint frequency.
-/
import FirstFoot.GeometricAngles

open Finset Real Filter
open scoped Topology ComplexConjugate

namespace HeatKernel.FirstFoot.Geometric
noncomputable section

open Turns Weyl Torus
open Wronskians
open Complex (I)
open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {t : ℝ} {u : Vec n}

def den (b : Fin n) (x : Vec n) := Weyl.delta (chart b x)

theorem plane_smooth (q : Fin n → ℤ) : ContDiff ℝ 2 (wave q) := by
  have hc : ContDiff ℝ 2 (fun a : ℝ => (a:ℂ)) := Complex.ofRealCLM.contDiff
  unfold wave
  apply contDiff_prod
  intro i _
  exact (contDiff_const.mul (hc.comp (contDiff_apply ℝ ℝ i))).cexp

theorem plane_line (q : Fin n → ℤ) (v x : Vec n) :
    HasDerivAt (fun s : ℝ => wave q (s • v+x)) (rate q v * wave q x) 0 := by
  simp_rw [Torus.wave_shift]
  exact (wave_line q v).mul_const _

section PlaneSum

variable {ι : Type} [Fintype ι] (q : ι → Fin n → ℤ) (a : ι → ℂ)

def planes (x : Vec n) := ∑ p, a p * wave (q p) x

theorem planes_smooth : ContDiff ℝ 2 (planes q a) :=
  ContDiff.sum (fun p _ => contDiff_const.mul (plane_smooth (q p)))

theorem planes_d (v : Vec n) :
    direction v (planes q a) = planes q (fun p => a p * rate (q p) v) := by
  funext x
  have h := along ((planes_smooth q a).of_le (by norm_num)) v x 0
  simp only [zero_smul,zero_add] at h
  apply h.unique
  simp only [planes,mul_assoc]
  exact HasDerivAt.fun_sum fun p _ => (plane_line (q p) v x).const_mul _

theorem planes_dd (v : Vec n) (x : Vec n) :
    second v (planes q a) x = ∑ p, rate (q p) v ^ 2 * (a p * wave (q p) x) := by
  rw [second,planes_d,planes_d,planes]
  refine sum_congr rfl fun p _ => ?_
  ring

theorem planes_radial (x : Vec n) :
    radial (planes q a) x = ∑ p, -(casimir (q p):ℂ) * (a p * wave (q p) x) := by
  simp only [radial,planes_dd,← Torus.multiplier,add_mul,div_mul_eq_mul_div,sub_mul,sum_mul]
  rw [sum_comm (s := (univ : Finset (Fin n))),planes]
  simp only [sub_div,sum_div,mul_sum,sum_sub_distrib,sum_add_distrib]

end PlaneSum

theorem den_planes (b : Fin n) :
    den b = planes (fun p : Equiv.Perm (Fin n) => relative b (staircase n ∘ p))
      (fun p => ((Equiv.Perm.sign p:ℤ):ℂ)) := by
  funext x
  simp only [den,Weyl.delta,alternant_sum,wave_chart,planes]

theorem den_smooth (b : Fin n) : ContDiff ℝ 2 (den b) := by
  rw [den_planes]
  exact planes_smooth _ _

theorem den_radial (b : Fin n) (x : Vec n) : radial (den b) x = 0 := by
  rw [den_planes,planes_radial]
  simp only [casimir_relative,casimir_permute,casimir_trivial (by have := b.isLt; omega : 0 < n),
    Complex.ofReal_zero,neg_zero,zero_mul,sum_const_zero]

end
end HeatKernel.FirstFoot.Geometric
