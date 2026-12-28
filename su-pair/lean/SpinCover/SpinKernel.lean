/-
Existence, uniqueness and normalization of the fundamental solution on the Clifford cover.
-/
import SpinCover.SpinTesting

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace
open MeasureTheory

variable {n m k : ℕ} {a : Frame n} {X Y : Tangent n} {g x z : GroupEl n}
  {f h : Space n} {u v : ℝ → Space n} {t s : ℝ}

theorem Tests.nonneg (p : Tests a u) (ht : 0 < t) (g : GroupEl n) : 0 ≤ u t g := by
  let f : Space n := ⟨fun x => max 0 (-u t x),continuous_const.max (u t).continuous.neg⟩
  have h : ‖‖f‖ • (1:Space n) - f‖ ≤ ‖f‖ := by
    apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    intro x
    change ‖‖f‖ * 1 - f x‖ ≤ ‖f‖
    rw [Real.norm_eq_abs,mul_one,abs_le]
    have hh := (le_abs_self _).trans (show |f x| ≤ ‖f‖ from f.norm_coe_le_norm x)
    have hx : 0 ≤ f x := le_max_left _ _
    constructor <;> linarith [norm_nonneg f]
  have he := (p.contract ht (‖f‖ • (1:Space n) - f)).trans h
  rw [map_sub,map_smul,p.mass ht,smul_eq_mul,mul_one,abs_le] at he
  by_contra! hneg
  have hx (x) : 0 ≤ -(u t x * f x) := by
    change 0 ≤ -(u t x * max 0 (-u t x))
    rcases le_total (u t x) 0 with h|h
    · exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg h (le_max_left _ _))
    rw [max_eq_left (neg_nonpos.mpr h),mul_zero,neg_zero]
  have hg : -(u t g * f g) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hneg.ne (ne_of_gt
      (show 0 < f g from lt_max_of_lt_right (neg_pos.mpr hneg))))
  have hp := integral_pos_of_integrable_nonneg_nonzero
    ((u t).continuous.fun_mul f.continuous).neg (prod_int (u t) f).neg hx hg
  simp only [Pi.neg_apply] at hp
  rw [integral_neg,← pairing_eq] at hp
  linarith

structure Fundamental (a : Frame n) (u : ℝ → Space n) : Prop extends Solution a u where
  source : Starts u (fun f => f 1)

theorem exists_kernel (hn : 2 ≤ n) (he : Even n) (a : Frame n) :
    ∃ u, Fundamental a u := by
  obtain ⟨A⟩ := sample_exists a
  exact ⟨_,((A.stable hn he).solution hn he),(A.tests hn he).starts⟩

namespace Fundamental

theorem tests (p : Fundamental a u) : Tests a u := by
  intro m v q s hs
  rw [pair_symm (v 0)]
  exact (p.toSolution.dual q.solution p.source q.starts hs).symm

theorem unique (p : Fundamental a u) (q : Fundamental a v) (ht : 0 < t) : u t = v t :=
  p.tests.unique q.tests ht

theorem nonneg (p : Fundamental a u) (ht : 0 < t) (g : GroupEl n) : 0 ≤ u t g :=
  p.tests.nonneg ht g

theorem mass (p : Fundamental a u) (ht : 0 < t) : (∫ g, u t g ∂haar n) = 1 := by
  simpa only [pairing_eq,ContinuousMap.one_apply,mul_one] using p.tests.mass ht

end Fundamental
end
end HeatKernel.Spin
