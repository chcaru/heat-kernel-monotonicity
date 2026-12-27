/-
Turn lengths (-1,11,-5,-5)/16. Every interlacing chain of width L
has frequency at most 11 L in the complex coordinate exp(i π s/8).
-/
import SU4.Weight

open Real Finset Filter
open scoped Topology Matrix.Norms.L2Operator

namespace HeatKernel.FirstFoot.Witness
noncomputable section

open Gaussian Wronskians Lattice
open RayCount Laurent Contour Sampling
open Turns Weyl MatrixHeat CommonRay

def turns (s : ℝ) : Vec 4 := ![-s/16, 11*s/16, -5*s/16, -5*s/16]

theorem turns_sum (s : ℝ) : ∑ i, turns s i = 0 := by
  simp [turns, Fin.sum_univ_succ]
  ring

def freqN (i j k l : ℕ) := (-(i:ℤ) + 11*j - 5*k - 5*l).natAbs
def freqR (k : ℕ) := k*π/8
def value (s : ℝ) (k : ℕ) := Real.cos (freqR k*s)
def rate (s : ℝ) (k : ℕ) := -freqR k * Real.sin (freqR k*s)

lemma atom (s : ℝ) (i j k l : ℕ) :
    ((zeta (turns s 0))^i * (zeta (turns s 1))^j * (zeta (turns s 2))^k *
      (zeta (turns s 3))^l).re = value s (freqN i j k l) := by
  have he : ∀ x : ℝ, zeta x = Complex.exp ((2*π*x:ℝ)*Complex.I) := by
    intro x
    unfold zeta Weyl.oscillation Weyl.freq
    congr 1
    push_cast
    ring
  let v : ℤ := -(i:ℤ) + 11*j - 5*k - 5*l
  have hh : value s (freqN i j k l) = Real.cos ((v:ℝ)*π/8*s) := by
    unfold value freqR freqN
    rw [show ((-(i:ℤ) + 11*j - 5*k - 5*l).natAbs:ℝ) = |(v:ℝ)| by
      rw [← Int.cast_natCast, Int.natCast_natAbs, Int.cast_abs]]
    rcases le_total 0 (v:ℝ) with h|h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h,neg_mul,neg_div,neg_mul,cos_neg]
  simp only [hh,he,← Complex.exp_nat_mul,← Complex.exp_add,← Complex.exp_ofReal_mul_I_re]
  congr 2
  simp [turns,v]
  ring

namespace Label

def eval (d : Label) (f : ℕ → ℝ) :=
  basis4 d.A d.B d.C fun i j k l => f (freqN i j k l)

theorem re (d : Label) (s : ℝ) : (character (turns s) d.m).re = d.eval (value s) := by
  rw [d.expand (turns_sum s)]
  simp only [schur,eval,basis4,basis3,basis2,Complex.re_sum,atom]

theorem mono (d : Label) {f g : ℕ → ℝ} (h : ∀ k, k ≤ 11*d.L → f k ≤ g k) :
    d.eval f ≤ d.eval g := by
  unfold eval basis4 basis3 basis2
  refine sum_le_sum fun p hp => sum_le_sum fun q hq => sum_le_sum fun r hr =>
    sum_le_sum fun u hu => sum_le_sum fun v hv => sum_le_sum fun w hw => ?_
  apply h
  simp only [mem_range,A,B,C] at hp hq hr hu hv hw
  unfold freqN row col
  simp only [A,B,C,L]
  omega

theorem count (d : Label) : d.eval (fun _ => 1) = d.D := by
  have h := d.re 0
  rw [show turns 0 = 0 by ext i; fin_cases i <;> simp [turns], character_origin, size] at h
  rw [show value 0 = fun _ => 1 by ext; simp [value]] at h
  exact h.symm

theorem const (d : Label) (c : ℝ) : d.eval (fun _ => c) = d.D*c := by
  rw [← d.count]
  simp only [eval,basis4,basis3,basis2,sum_mul,one_mul]

theorem deriv (d : Label) (s : ℝ) :
    HasDerivAt (fun y => d.eval (value y)) (d.eval (rate s)) s := by
  unfold eval basis4 basis3 basis2
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    HasDerivAt.fun_sum fun k _ => HasDerivAt.fun_sum fun a _ =>
    HasDerivAt.fun_sum fun b _ => HasDerivAt.fun_sum fun c _ => ?_
  change HasDerivAt (fun y => value y _) (rate s _) s
  unfold value rate
  convert ((hasDerivAt_id' s).const_mul _).cos using 1
  ring

end Label

end
end HeatKernel.FirstFoot.Witness
