/-
The affine path from real trace to heat density is a power sum profile with a uniform positive slope.
-/
import ClassicalGroups.Index

open Finset Real Filter
open scoped Topology ComplexConjugate InnerProductSpace

namespace HeatKernel.ClassicalGroups
noncomputable section

namespace Polar

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open Family

namespace Model

variable [FiniteDimensional ℂ E] (M : Model E)

variable {t s : ℝ}

def deform (t s : ℝ) (P : M.El) := (1-s) * (tr (rep P)).re + s * M.heat t 1 P

def blend (t s : ℝ) (x : Coord M.r) :=
  (1-s) * (4 * (∑ i, x i) - 2*M.r + M.G.extra) + s * M.G.radial t x

theorem defining_trace (P : M.El) :
    (tr (rep P)).re = 4 * (∑ i, M.x P i) - 2*M.r + M.G.extra := by
  have he := congrArg Complex.re (wave_trace P 0)
  have hv : moment P 0 = (2 * M.r + (M.G.extra : ℝ)) / 2 := by
    simp [moment,M.dim]
  norm_num [wave,hv,M.sum_x] at he
  linarith

theorem path_eq (t s : ℝ) : M.deform t s = M.value (M.blend t s) := by
  funext P
  rw [deform,M.defining_trace]
  rfl

omit [FiniteDimensional ℂ E] in
theorem blend_profile (ht : 0 < t) (s : ℝ) : Profile (M.blend t s) := by
  have hl : ContDiff ℝ 2 (lifted (r := M.r) M.G t) :=
    contDiff_const.mul (collect_smooth.comp (array_smooth M.G ht))
  refine ⟨M.r,fun y => (1-s) * (4 * y 0 - 2*M.r + M.G.extra) +
    s * lifted M.G t y,by fun_prop,fun x => ?_⟩
  simp [blend,lifted_eq _ ht,sums,pS]

omit [FiniteDimensional ℂ E] in
theorem blend_smooth (ht : 0 < t) (s : ℝ) : Differentiable ℝ (M.blend t s) := by
  have h := M.G.radial_diff M.r ht
  unfold blend
  fun_prop

omit [FiniteDimensional ℂ E] in
theorem blend_dir (ht : 0 < t) {x : Coord M.r} (hx : 0 ≤ x)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (i : Fin M.r) : 0 < dir (M.blend t s) i x := by
  have hh := slice_deriv (M.G.radial_diff _ ht) x i (x i)
  rw [Function.update_eq_self] at hh
  have he : slice (M.blend t s) x i = fun z => (1-s) *
      (4 * ((∑ j ∈ univ.erase i, x j) + z) - 2*M.r + M.G.extra) +
      s * slice (M.G.radial t) x i z := by
    funext z
    unfold slice blend
    rw [← sum_erase_add _ _ (mem_univ i),Function.update_self]
    have h' : (∑ j ∈ univ.erase i, Function.update x i z j) = ∑ j ∈ univ.erase i, x j :=
      sum_congr rfl fun j hj => by rw [Function.update_of_ne (mem_erase.mp hj).1]
    rw [h']
  have hd := ((((((hasDerivAt_id' (x i)).const_add
    (∑ j ∈ univ.erase i, x j)).const_mul 4).sub_const (2*(M.r:ℝ))).add_const
      (M.G.extra:ℝ)).const_mul (1-s)).fun_add (hh.const_mul s)
  rw [dir,he,hd.deriv]
  have hp := (M.G.slope_pos _ ht).trans_le (M.G.dir_lower ht hx i)
  rcases hs.1.eq_or_lt with h|h
  · rw [← h]; norm_num
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) (by norm_num)) (mul_pos h hp)
end Model

end Polar
end
end HeatKernel.ClassicalGroups
