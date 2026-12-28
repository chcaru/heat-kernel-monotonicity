/-
Differentiability in time of the lifted determinant, including every
wall. Its time derivative is continuous jointly in time and the power sums.
-/
import ClassicalGroups.LiveTime

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar


open Family

variable {r : ℕ}

variable [NeZero r] (G : Family) {t : ℝ}

def increment (t : ℝ) (y : Coord r) (i : Fin r) := live G (i.rev.val+1) t y

def speed (t : ℝ) (y : Coord r) :=
  G.energy (@Fin.val r) * G.factor r t * collect (array G t y) +
    G.factor r t * fderiv ℝ collect (array G t y) (increment G t y)

theorem array_time (ht : 0 < t) (y : Coord r) :
    HasDerivAt (fun s => array G s y) (increment G t y) t :=
  hasDerivAt_pi.mpr fun i => opSeries_time G i.rev ht (companion y)

theorem lifted_time (ht : 0 < t) (y : Coord r) :
    HasDerivAt (fun s => lifted G s y) (speed G t y) t :=
  (G.factor_time r t).fun_mul (((collect_smooth (r := r)).differentiable
    (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (array_time G ht y))

theorem array_joint (ht : 0 < t) (y : Coord r) :
    ContinuousAt (Function.uncurry (array G)) (t,y) :=
  continuousAt_pi.mpr fun i => live_joint G i.rev ht y

theorem increment_joint (ht : 0 < t) (y : Coord r) :
    ContinuousAt (Function.uncurry (increment G)) (t,y) :=
  continuousAt_pi.mpr fun i => live_joint G (i.rev.val+1) ht y

theorem lifted_joint (ht : 0 < t) (y : Coord r) :
    ContinuousAt (Function.uncurry (lifted G)) (t,y) :=
  ((G.factor_cont r).continuousAt.comp (x := (t,y)) continuousAt_fst).mul
    ((collect_smooth (r := r)).continuous.continuousAt.comp (array_joint G ht y))

theorem speed_joint (ht : 0 < t) (y : Coord r) :
    ContinuousAt (Function.uncurry (speed G)) (t,y) := by
  have ha := array_joint G ht y
  have hc := collect_smooth (r := r)
  have hf : ContinuousAt (fun p : ℝ × Coord r => G.factor r p.1) (t,y) :=
    (G.factor_cont r).continuousAt.comp (x := (t,y)) continuousAt_fst
  exact ((continuousAt_const.mul hf).mul (hc.continuous.continuousAt.comp ha)).add
    (hf.mul (((hc.continuous_fderiv (by norm_num)).continuousAt.comp ha).clm_apply
      (increment_joint G ht y)))

theorem heat_angle_time (ht : 0 < t) (θ : Coord r) :
    HasDerivAt (fun s => G.angular s θ) (speed G t (sums r (coords θ))) t := by
  apply (lifted_time G ht _).congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds ht] with s hs
  exact (lifted_eq G hs _).symm
end Polar
end
end HeatKernel.ClassicalGroups
