/-
Evaluation on traceless angles. For each finite time this is the real
heat kernel up to an additive constant and a positive scalar. At the
compactification point it is a positive multiple of the cosine sum.
-/
import CommonRay.Uniform

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.CommonRay
noncomputable section

open Turns Weyl MatrixHeat Wronskians
open Gaussian Lattice RayCount Laurent Contour Sampling

variable {n : ℕ}

variable {u : Vec n} {a t : ℝ}

def flat (hn : 0 < n) (a : ℝ) (q : Time) (u : Vec n) : ℝ :=
  (family hn q (a,point u)).re - (family hn q (a,point 0)).re

theorem by_sector (hn : 0 < n) (ha : 0 < a) (q : Time) (hu : ∑ i, u i = 0) (h : ℤ) :
    HasSum (fun m : Fiber n h => shade m.val q * mode a u m.val)
      (sector hn h q (a,point u)).re := by
  have hs := Complex.hasSum_re (sector_sum hn h q ((a:ℂ),point u) ha)
  refine hs.congr_fun fun m => ?_
  have he : term hn m.val (a,point u) = Weyl.summand a u m.val := by
    rw [MatrixHeat.term,damp_real,chi_point hn hu,Weyl.summand,Weyl.weight]
    ring
  rw [he,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  rfl

theorem by_diff (hn : 0 < n) (ha : 0 < a) (q : Time) (hu : ∑ i, u i = 0) (h : ℤ) :
    HasSum (fun m : Fiber n h => shade m.val q * (mode a u m.val - mode a 0 m.val))
      ((sector hn h q (a,point u)).re - (sector hn h q (a,point 0)).re) := by
  simp only [mul_sub]
  exact (by_sector hn ha q hu h).sub (by_sector hn ha q (by simp) h)

theorem flat_limit (hn : 2 ≤ n) (ha : 0 < a) (hu : ∑ i, u i = 0) :
    flat (by omega : 0 < n) a limitTime u = multiplicity a n * (cosine u - n) := by
  simp only [flat,family,Complex.re_sum,← sum_sub_distrib,multiplicity,sum_mul]
  apply sum_congr rfl
  intro i _
  have hs := by_diff (show 0 < n by omega) ha limitTime hu i.val
  exact hs.unique (((coefficient_sum ha i).hasSum.mul_right _).congr_fun
    (fun m => infinity_mode hn ha hu m.val))

theorem flat_heat (hn : 2 ≤ n) (ha : 0 < a) (hat : a ≤ t) (hu : ∑ i, u i = 0) :
    flat (by omega : 0 < n) a (index hat) u =
      exp ((t-a)*gap n) * ((∑ i : Fin n, (Weyl.sector t u i.val).re) -
        (∑ i : Fin n, (Weyl.sector t (0:Vec n) i.val).re)) := by
  simp only [flat,family,Complex.re_sum,← sum_sub_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  have ht := ha.trans_le hat
  have ht' (v : Vec n) := Complex.hasSum_re (Weyl.summable ht v i.val).hasSum
  exact (by_diff (by omega) ha (index hat) hu i.val).unique
    ((((ht' u).sub (ht' 0)).mul_left _).congr_fun fun m => scale_mode hn ha hat hu m.val)

def factor (n : ℕ) (a t : ℝ) : ℝ := exp ((t-a)*gap n) * n.factorial

theorem factor_pos (n : ℕ) (a t : ℝ) : 0 < factor n a t :=
  mul_pos (exp_pos _) (by exact_mod_cast Nat.factorial_pos n)

theorem flat_difference (hn : 2 ≤ n) (ha : 0 < a) (hat : a ≤ t) (hu : ∑ i, u i = 0) :
    flat (by omega : 0 < n) a (index hat) u =
      factor n a t * ((Weyl.kernel t u).re - (Weyl.kernel t (0:Vec n)).re) := by
  have he (v : Vec n) : ∑ i : Fin n, (Weyl.sector t v i.val).re =
      (n.factorial:ℝ) * (Weyl.kernel t v).re := by
    have hp : (n.factorial:ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
    rw [← Complex.re_sum]
    have hk : (n.factorial:ℂ) * Weyl.kernel t v = ∑ i : Fin n, Weyl.sector t v i.val := by
      rw [Weyl.kernel,mul_div_cancel₀ _ hp]
    rw [← hk,Complex.mul_re,Complex.natCast_im,Complex.natCast_re,zero_mul,sub_zero]
  rw [flat_heat hn ha hat hu,he u,he 0,factor]
  ring

end
end HeatKernel.FirstFoot.CommonRay
