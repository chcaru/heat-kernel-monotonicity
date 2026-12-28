/-
The weighted angular Laplacian under a smooth change of coordinates.
-/
import ClassicalGroups.ChainRule

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar


open Family

variable {r : ℕ}

variable {m : ℕ} {F : Coord m → ℝ} {W : Coord r → ℝ} {u : Fin m → Coord r → ℝ}

theorem angular_chain_part (hf : ContDiff ℝ 2 F) (hw : ContDiff ℝ 1 W)
    (hu : ∀ i, ContDiff ℝ 2 (u i)) (θ : Coord r) (a : Fin r) :
    deriv (fun s => slice W θ a s * deriv (slice (fun x => F (fun i => u i x)) θ a) s) (θ a) =
    (∑ i, dir F i (fun j => u j θ) * divPart W (u i) a θ) +
      W θ * ∑ i, ∑ j, second F i j (fun l => u l θ) * (dir (u i) a θ * dir (u j) a θ) := by
  let U := fun s i => u i (Function.update θ a s)
  let V := fun s i => dir (u i) a (Function.update θ a s)
  have hd (i) : HasDerivAt (fun s => slice W θ a s * V s i) (divPart W (u i) a θ) (θ a) := by
    have hh := slice_deriv ((hw.mul (dir_smooth (hu i) a)).differentiable one_ne_zero) θ a (θ a)
    rw [Function.update_eq_self] at hh
    exact hh
  have he := weighted_chain hf (slice W θ a) U V (θ a)
    (fun s i => slice_deriv ((hu i).differentiable (by norm_num)) θ a s) _ hd
  simpa only [slice,U,V,Function.update_eq_self] using! he.deriv

theorem angular_chain (hf : ContDiff ℝ 2 F) (hw : ContDiff ℝ 1 W)
    (hu : ∀ i, ContDiff ℝ 2 (u i)) (θ : Coord r) :
    lap W (fun x => F (fun i => u i x)) θ =
      secondSum F (fun j => u j θ) (fun i => lap W (u i) θ)
        (fun i j => W θ * dot (u i) (u j) θ) := by
  unfold lap
  simp_rw [angular_chain_part hf hw hu θ]
  rw [chain_sum F _ _ (fun a i => divPart W (u i) a θ)
    (fun a i => dir (u i) a θ)]
  congr 1
  funext i
  exact (lap_eq _ _ _).symm

theorem second_scale (F : Coord m → ℝ) (x b : Coord m) (C : Fin m → Fin m → ℝ) (w : ℝ) :
    secondSum F x (fun i => w * b i) (fun i j => w * C i j) = w * secondSum F x b C := by
  simp only [secondSum,mul_add,mul_sum,mul_left_comm w]
end Polar
end
end HeatKernel.ClassicalGroups
