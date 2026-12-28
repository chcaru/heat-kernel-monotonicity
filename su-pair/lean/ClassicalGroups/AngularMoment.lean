/-
Angular first and second derivatives of the lifted moment.
This step uses only the one-particle weight.
-/
import ClassicalGroups.PairDrift

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar


open Family

variable {r : ℕ}

def mAngle (G : Family) (k : ℕ) (θ : Coord r) := liftS G (coords θ) (k+1)

def dot (f g : Coord r → ℝ) (θ : Coord r) := ∑ i, dir f i θ * dir g i θ

variable (G : Family) (k l : ℕ)

theorem smooth_mAngle : ContDiff ℝ 2 (mAngle G k (r := r)) := by
  unfold mAngle liftS pS
  have hh := coords_smooth (r := r)
  fun_prop

theorem mAngle_dir (i : Fin r) (θ : Coord r) :
    dir (mAngle G k) i θ = (k+1:ℝ) * point (θ i)^k * (-sin (θ i)/2) := by
  have he : slice (mAngle G k) θ i = fun u =>
      ((∑ j ∈ univ.erase i, point (θ j)^(k+1)) + point u^(k+1)) + G.extra / 2 := by
    funext u
    unfold slice mAngle liftS pS coords
    rw [← sum_erase_add _ _ (mem_univ i)]
    simp only [Function.comp_apply,Function.update_self]
    congr 2
    exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
  rw [dir,he]
  simpa using ((((point_deriv (θ i)).fun_pow (k+1)).const_add
    (∑ j ∈ univ.erase i, point (θ j)^(k+1))).add_const (G.extra / 2:ℝ)).deriv

theorem dot_moment (θ : Coord r) :
    dot (mAngle G k) (mAngle G l) θ = (k+1:ℝ) * (l+1:ℝ) *
      (liftS G (coords θ) (k+l+1) - liftS G (coords θ) (k+l+2)) := by
  rw [dot,liftS,liftS,add_sub_add_right_eq_sub,pS,pS,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mAngle_dir,mAngle_dir]
  simp only [coords,Function.comp_apply,pow_add]
  linear_combination (k+1:ℝ) * (l+1:ℝ) * point (θ i)^k * point (θ i)^l * point_square (θ i)

theorem basic_div (θ : Coord r) (i : Fin r) :
    divPart G.plain (mAngle G k) i θ =
      G.plain θ * (k+1:ℝ) * ((k+G.alpha) * point (θ i)^k -
        (k+G.shift+1) * point (θ i)^(k+1)) := by
  let z := ∏ j ∈ univ.erase i, G.weight (θ j)
  have hu (u) : G.plain (Function.update θ i u) = z * G.weight u :=
    congrFun (slice_tensor (fun _ => G.weight) θ i) u
  have ht := hu (θ i)
  rw [Function.update_eq_self] at ht
  have he : slice (fun y => G.plain y * dir (mAngle G k) i y) θ i =
      fun u => (z * (k+1:ℝ)) * (G.flux u * point u^k) := by
    funext u
    rw [slice,mAngle_dir,Function.update_self,hu,flux]
    ring
  rw [divPart,dir,he,ht]
  apply ((G.flux_power k (θ i)).const_mul (z*(k+1:ℝ))).deriv.trans
  ring

theorem basic_lap (θ : Coord r) :
    lap G.plain (mAngle G k) θ =
      G.plain θ * (k+1:ℝ) * ((k+G.alpha)*pS (coords θ) k -
        (k+G.shift+1)*pS (coords θ) (k+1)) := by
  simp only [lap_eq,basic_div,pS,coords,Function.comp_apply,mul_sum,← sum_sub_distrib,mul_sub]
end Polar
end
end HeatKernel.ClassicalGroups
