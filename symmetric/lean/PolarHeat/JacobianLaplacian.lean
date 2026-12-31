/-
The Euclidean Laplacian of each half density divided by the half density.
-/
import PolarHeat.JacobianSlope

open Finset Real Filter
open scoped Topology

namespace PolarHeat.ClassicalType
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE Face

variable {f : Fin 3 → V} {r : ℝ} {x y z : V} {L : Submodule ℤ V}
    {ι : Type} [Fintype ι] {R : ι → Factor V}

open Triple
open scoped ContDiff

namespace Jacobian

variable {p g : ℝ → ℝ} {C : ℝ}

lemma Derives.second (d : Derives g p) (hp : Law p C) (h : Generic R x) (v : V) :
    second (half R g) x v v = half R g x *
      (⟪vector R p x,v⟫^2 + diagonal R p C x v) := by
  have hd : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x
  have ht := ((d.regular h).fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hs := (ht.hasFDerivAt.comp_hasDerivAt_of_eq 0 hd (by simp)).clm_apply
    (hasDerivAt_const (0:ℝ) v)
  simp only [Function.comp_def,map_zero,add_zero] at hs
  apply hs.unique
  have b := (d.line h v).mul (h.vector_deriv hp v)
  refine (b.congr_deriv ?_).congr_of_eventuallyEq ?_
  · simp only [zero_smul,add_zero]
    ring
  filter_upwards [hd.continuousAt.eventually (show ∀ᶠ z in 𝓝 (x+(0:ℝ) • v), Generic R z by
    simpa using h.near)] with t ht'
  simp only [Pi.mul_apply,d.first ht']

variable [FiniteDimensional ℝ V]

def lap (u : V → ℝ) (x : V) :=
  ∑ i, let v := stdOrthonormalBasis ℝ V i; second u x v v

theorem Derives.quotient (d : Derives g p) (hp : Law p C) (h : Generic R x) :
    lap (half R g) x / half R g x = pot R p C x := by
  have he : half R g x ≠ 0 := (exp_pos _).ne'
  simp only [lap,d.second hp h,← mul_sum,sum_add_distrib,squares,diagonal_sum]
  rw [mul_div_cancel_left₀ _ he,add_comm,pot]
end Jacobian
end
end PolarHeat.ClassicalType
