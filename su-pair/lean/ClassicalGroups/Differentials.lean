/-
Coordinate derivatives, the divergence identity, and zero end flux for
functions of the cosine coordinates.
-/
import ClassicalGroups.AngularHeat

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

variable {r : ℕ}

def dir (f : Coord r → ℝ) (i : Fin r) (x : Coord r) := deriv (slice f x i) (x i)

def divPart (W f : Coord r → ℝ) (i : Fin r) := dir (fun y => W y * dir f i y) i

theorem dir_update (f : Coord r → ℝ) (x : Coord r) (i : Fin r) (s : ℝ) :
    dir f i (Function.update x i s) = deriv (slice f x i) s := by
  unfold dir slice
  simp [Function.update_idem]

theorem lap_eq (W f : Coord r → ℝ) (x : Coord r) :
    lap W f x = ∑ i, divPart W f i x := by
  refine sum_congr rfl fun i _ => ?_
  change _ = deriv (slice (fun y => W y * dir f i y) x i) (x i)
  simp only [← dir_update f]
  rfl

theorem update_deriv (x : Coord r) (i : Fin r) (s : ℝ) :
    HasDerivAt (Function.update x i) (Pi.single i 1) s := by
  apply hasDerivAt_pi.mpr
  intro j
  by_cases h : j = i
  · subst j
    simpa using hasDerivAt_id' s
  simp only [Function.update_of_ne h,Pi.single_eq_of_ne h]
  exact hasDerivAt_const _ _

variable {f g W : Coord r → ℝ}

theorem slice_deriv (hf : Differentiable ℝ f) (x : Coord r) (i : Fin r) (s : ℝ) :
    HasDerivAt (slice f x i) (dir f i (Function.update x i s)) s := by
  rw [dir_update]
  exact ((hf.comp (update_diff x i)) s).hasDerivAt

theorem dir_apply (hf : Differentiable ℝ f) (i : Fin r) (x : Coord r) :
    dir f i x = fderiv ℝ f x (Pi.single i 1) := by
  have h := (hf _).hasFDerivAt.comp_hasDerivAt (x i) (update_deriv x i (x i))
  rw [Function.update_eq_self] at h
  exact h.deriv

theorem dir_smooth (hf : ContDiff ℝ 2 f) (i : Fin r) : ContDiff ℝ 1 (dir f i) := by
  rw [funext (dir_apply (hf.differentiable (by norm_num)) i)]
  exact (hf.fderiv_right (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)).clm_apply contDiff_const

theorem dir_cont (hf : ContDiff ℝ 1 f) (i : Fin r) : Continuous (dir f i) := by
  rw [funext (dir_apply (hf.differentiable (by norm_num)) i)]
  exact (hf.continuous_fderiv (by norm_num)).clm_apply continuous_const

theorem divPart_cont (hw : ContDiff ℝ 1 W) (hf : ContDiff ℝ 2 f) (i : Fin r) :
    Continuous (divPart W f i) :=
  dir_cont (hw.mul (dir_smooth hf i)) i

theorem lap_cont (hw : ContDiff ℝ 1 W) (hf : ContDiff ℝ 2 f) : Continuous (lap W f) := by
  simp_rw [show lap W f = fun x => ∑ i, divPart W f i x from funext (lap_eq W f)]
  exact continuous_finsetSum _ fun i _ => divPart_cont hw hf i

open Family

theorem slice_coords (f : Coord r → ℝ) (x : Coord r) (i : Fin r) :
    slice (f ∘ coords) x i = slice f (coords x) i ∘ point := by
  funext t
  apply congrArg f
  funext j
  by_cases h : j = i
  · simp [coords,h]
  simp [coords,Function.update_of_ne h]

theorem dir_coords (hf : Differentiable ℝ f) (x : Coord r) (i : Fin r) :
    dir (f ∘ coords) i x = dir f i (coords x) * (-sin (x i)/2) := by
  rw [dir, slice_coords]
  have h := slice_deriv hf (coords x) i (coords x i)
  rw [Function.update_eq_self] at h
  exact (h.comp (x i) (point_deriv (x i))).deriv

theorem neumann (hf : Differentiable ℝ f) (x : Coord r) (i : Fin r)
    (h : x i = 0 ∨ x i = π) : dir (f ∘ coords) i x = 0 := by
  rw [dir_coords hf]
  rcases h with h|h <;> simp [h]
end
end HeatKernel.ClassicalGroups
