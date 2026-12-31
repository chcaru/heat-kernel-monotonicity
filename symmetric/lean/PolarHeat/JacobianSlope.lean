/-
Directional derivative of each half density without subtracting the two gradients.
-/
import PolarHeat.JacobianProducts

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

lemma Derives.regular (d : Derives g p) (h : Generic R x) :
    ContDiffAt ℝ 2 (half R g) x := by
  refine ContDiffAt.exp (ContDiffAt.sum fun i _ => contDiffAt_const.mul ?_)
  exact (d.smooth.comp (contDiff_const.inner ℝ contDiff_id)).contDiffAt.log (d.ne (h i))

lemma Derives.line (d : Derives g p) (h : Generic R x) (v : V) :
    HasDerivAt (fun t : ℝ => half R g (x + t • v))
      (half R g x * ⟪vector R p x,v⟫) 0 := by
  let a (i : ι) (t : ℝ) := (R i).m / 2 * log (g ⟪(R i).a,x+t • v⟫)
  have b : HasDerivAt (fun t : ℝ => ∑ i, a i t) ⟪vector R p x,v⟫ 0 := by
    rw [vector_test]
    apply HasDerivAt.fun_sum
    intro i _
    have e : HasDerivAt (fun t : ℝ => ⟪(R i).a,x+t • v⟫) ⟪(R i).a,v⟫ 0 := by
      simp only [inner_add_right,real_inner_smul_right]
      simpa using ((hasDerivAt_id' (0:ℝ)).mul_const ⟪(R i).a,v⟫).const_add ⟪(R i).a,x⟫
    simpa only [a,Function.comp_def,mul_assoc,smul_eq_mul] using!
      (((d.slope (h i)).comp_of_eq 0 e (by simp)).const_mul ((R i).m/2))
  simpa only [a,zero_smul,add_zero,half] using b.exp

lemma Derives.first (d : Derives g p) (h : Generic R x) (v : V) :
    fderiv ℝ (half R g) x v = half R g x * ⟪vector R p x,v⟫ :=
  (fixed_line ((d.regular h).differentiableAt (by norm_num)) v).unique (d.line h v)
end Jacobian
end
end PolarHeat.ClassicalType
