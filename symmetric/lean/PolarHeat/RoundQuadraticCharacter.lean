/-
The second space consists precisely of restrictions of homogeneous quadratic harmonics.
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import PolarHeat.RoundQuadraticHomogeneity

open MeasureTheory Metric Finset Filter Module
open scoped RealInnerProductSpace Topology ContDiff

namespace PolarHeat.Round.Harmonics
noncomputable section

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V]
    {u v w : V}

open InnerProductSpace
open scoped Laplacian
variable (A : V →L[ℝ] V)

variable [Nontrivial V]

theorem quadratic_iff {f : C(S V,ℝ)} : f ∈ twoSpace V ↔ Restriction 2 f := by
  rw [trace_iff]
  constructor
  · rintro ⟨A,_,ha,h⟩
    refine ⟨_,fun y => (harmonic_iff A y).mpr ha,fun t y => ?_,h⟩
    simp only [quadratic,map_smul,real_inner_smul_left,real_inner_smul_right]
    ring
  rintro ⟨g,hg,h,hf⟩
  let B := fderiv ℝ (fderiv ℝ g) 0
  let T : V →L[ℝ] V := (1/2:ℝ) • ((toDual ℝ V).symm.toContinuousLinearMap.comp B)
  have ht (x y : V) : ⟪T x,y⟫ = (1/2:ℝ) * B x y := by
    simp [T,real_inner_smul_left,toDual_symm_apply]
  have he : quadratic T = g := by
    funext x
    rw [quadratic,real_inner_comm,ht,show B x x = _ from quadratic_radial hg h x]
    ring
  refine ⟨T,fun x y => ?_,(harmonic_iff T 0).mp (he.symm ▸ hg 0),by rw [he]; exact hf⟩
  rw [real_inner_comm (T y),ht,ht]
  exact congrArg ((1/2:ℝ) * ·) (((hg 0).1.isSymmSndFDerivAt (by simp)).eq x y)
end
end PolarHeat.Round.Harmonics
