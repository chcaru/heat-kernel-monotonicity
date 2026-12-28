/-
A single weighted chain rule for a collection of scalar coordinates.
It is applied to torus slices and to matrix exponential curves.
-/
import ClassicalGroups.JacobianDrift

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar


open Family

variable {r : ℕ}

variable {m : ℕ} {F : Coord r → ℝ}

theorem chain_first (hf : Differentiable ℝ F) (u v : ℝ → Coord r) (s : ℝ)
    (h : ∀ i, HasDerivAt (fun y => u y i) (v s i) s) :
    HasDerivAt (fun y => F (u y)) (∑ i, dir F i (u s) * v s i) s := by
  have hu : HasDerivAt u (v s) s := hasDerivAt_pi.mpr h
  apply ((hf _).hasFDerivAt.comp_hasDerivAt s hu).congr_deriv
  conv_lhs => rw [← expand_vector (v s),map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,smul_eq_mul,dir_apply hf,mul_comm]

def second (F : Coord r → ℝ) (i j : Fin r) := dir (dir F i) j

theorem weighted_chain (hf : ContDiff ℝ 2 F) (W : ℝ → ℝ) (u v : ℝ → Coord r) (s : ℝ)
    (h : ∀ z i, HasDerivAt (fun y => u y i) (v z i) z)
    (d : Coord r) (hd : ∀ i, HasDerivAt (fun y => W y * v y i) (d i) s) :
    HasDerivAt (fun z => W z * deriv (fun y => F (u y)) z)
      ((∑ i, dir F i (u s) * d i) +
       W s * ∑ i, ∑ j, second F i j (u s) * (v s i * v s j)) s := by
  have he : (fun z => W z * deriv (fun y => F (u y)) z) =
      fun z => ∑ i, dir F i (u z) * (W z * v z i) := by
    funext z
    rw [(chain_first (hf.differentiable (by norm_num)) u v z (h z)).deriv,mul_sum]
    exact sum_congr rfl fun i _ => mul_left_comm ..
  rw [he]
  have ha (i) := chain_first ((dir_smooth hf i).differentiable one_ne_zero) u v s (h s)
  apply (HasDerivAt.fun_sum (u := univ) (A := fun i z => dir F i (u z) * (W z * v z i))
    (fun i _ => (ha i).fun_mul (hd i))).congr_deriv
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [add_comm,mul_sum,Finset.sum_mul]
  exact congrArg (_ + ·) (sum_congr rfl fun _ _ => by unfold second;ring)

def secondSum (F : Coord r → ℝ) (x b : Coord r) (C : Fin r → Fin r → ℝ) :=
  (∑ i, dir F i x * b i) + ∑ i, ∑ j, second F i j x * C i j

theorem chain_sum {ι : Type} [Fintype ι] (F : Coord r → ℝ)
    (x : Coord r) (w : ℝ) (d v : ι → Coord r) :
    ∑ a, ((∑ i, dir F i x * d a i) + w * ∑ i, ∑ j, second F i j x * (v a i * v a j)) =
      secondSum F x (fun i => ∑ a, d a i) (fun i j => w * ∑ a, v a i * v a j) := by
  rw [sum_add_distrib,sum_comm,secondSum]
  congr 1
  · simp_rw [← mul_sum]
  rw [← mul_sum,sum_comm]
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
end Polar
end
end HeatKernel.ClassicalGroups
