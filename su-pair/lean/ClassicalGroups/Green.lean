/-
A zero-flux Green identity on the angular box. An ordinary product
rule and the fundamental theorem are used on each coordinate slice.
-/
import ClassicalGroups.Differentials

open Finset Real Filter
open scoped Topology

namespace HeatKernel.ClassicalGroups
noncomputable section

open MeasureTheory Family

variable {r : ℕ}

def unbox (u : Chamber r) : Coord r := fun i => u i

@[fun_prop] theorem unbox_cont : Continuous (@unbox r) := by unfold unbox; fun_prop

theorem slice_integral_zero (i : Fin r) {F : Coord r → ℝ} (hc : Continuous F)
    (h : ∀ x, (∫ s in (0:ℝ)..π, slice F x i s) = 0) :
    (∫ u, F (unbox u) ∂cubeMeasure r) = 0 := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ r =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+1) => Angle) i
    have he : MeasurePreserving e.symm (arcMeasure.prod (cubeMeasure r)) (cubeMeasure (r+1)) :=
      (measurePreserving_piFinSuccAbove (fun _ => arcMeasure) i).symm
    have hi : Integrable (fun z => F (unbox (e.symm z))) (arcMeasure.prod (cubeMeasure r)) :=
      he.integrable_comp_of_integrable (integrable_cube (hc.comp unbox_cont))
    rw [← he.integral_comp' (fun u => F (unbox u)),integral_prod_symm _ hi]
    have hh (v : Chamber r) : (∫ a, F (unbox (e.symm (a,v))) ∂arcMeasure) = 0 := by
      let x := unbox (e.symm (⟨0,le_rfl,pi_pos.le⟩,v))
      have h' := h x
      rw [← arcIntegral] at h'
      refine Eq.trans ?_ h'
      apply integral_congr_ae
      refine ae_of_all _ fun a => congrArg F ?_
      funext j
      cases j using Fin.succAboveCases i with
      | x =>
        rw [Function.update_self]
        exact congrArg Subtype.val (i.insertNth_apply_same (α := fun _ => Angle) a v)
      | p k =>
        rw [Function.update_of_ne (Fin.succAbove_ne i k)]
        exact congrArg Subtype.val ((i.insertNth_apply_succAbove (α := fun _ => Angle) a v k).trans
          (i.insertNth_apply_succAbove (α := fun _ => Angle) (⟨0,le_rfl,pi_pos.le⟩ : Angle) v k).symm)
    simp only [hh,integral_zero]

variable {f g W : Coord r → ℝ}

def current (W f g : Coord r → ℝ) (i : Fin r) (x : Coord r) :=
  g x * (W x * dir f i x) - f x * (W x * dir g i x)

theorem current_deriv (hw : ContDiff ℝ 1 W) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (x : Coord r) (i : Fin r) (s : ℝ) :
    HasDerivAt (slice (current W f g i) x i)
      (slice (fun y => g y * divPart W f i y - f y * divPart W g i y) x i s) s := by
  have hd {u : Coord r → ℝ} (hu : ContDiff ℝ 2 u) :=
    slice_deriv ((hw.mul (dir_smooth hu i)).differentiable (by norm_num)) (x := x) (i := i) s
  refine (((slice_deriv (hg.differentiable (by norm_num)) x i s).fun_mul (hd hf)).fun_sub
    ((slice_deriv (hf.differentiable (by norm_num)) x i s).fun_mul (hd hg))).congr_deriv ?_
  simp only [slice,divPart]
  ring


def Ends (f : Coord r → ℝ) :=
  ∀ x i, x i = 0 ∨ x i = π → dir f i x = 0

theorem green_part (hw : ContDiff ℝ 1 W) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (ef : Ends f) (eg : Ends g) (i : Fin r) :
    (∫ u, g (unbox u) * divPart W f i (unbox u) - f (unbox u) * divPart W g i (unbox u)
      ∂cubeMeasure r) = 0 := by
  let D := fun y => g y * divPart W f i y - f y * divPart W g i y
  have hd : Continuous D := (hg.continuous.mul (divPart_cont hw hf i)).sub
    (hf.continuous.mul (divPart_cont hw hg i))
  apply slice_integral_zero i hd
  intro x
  have he (s : ℝ) (h : s = 0 ∨ s = π) : slice (current W f g i) x i s = 0 := by
    have hs : Function.update x i s i = 0 ∨ Function.update x i s i = π := by simpa
    simp only [slice,current,ef _ i hs,eg _ i hs,mul_zero,sub_self]
  have hc : Continuous (slice D x i) := hd.comp (update_diff x i).continuous
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => current_deriv hw hf hg x i s)
    (hc.intervalIntegrable _ _),he π (Or.inr rfl),he 0 (Or.inl rfl),sub_zero]

theorem green (hw : ContDiff ℝ 1 W) (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (ef : Ends f) (eg : Ends g) :
    (∫ u, g (unbox u) * lap W f (unbox u) ∂cubeMeasure r) =
    ∫ u, f (unbox u) * lap W g (unbox u) ∂cubeMeasure r := by
  rw [← sub_eq_zero,← integral_sub (f := fun u => g (unbox u) * lap W f (unbox u))
    (g := fun u => f (unbox u) * lap W g (unbox u))
    (integrable_cube ((hg.continuous.mul (lap_cont hw hf)).comp unbox_cont))
    (integrable_cube ((hf.continuous.mul (lap_cont hw hg)).comp unbox_cont))]
  simp only [lap_eq, mul_sum,← sum_sub_distrib]
  rw [integral_finsetSum]
  · exact sum_eq_zero fun i _ => green_part hw hf hg ef eg i
  · intro i _
    exact integrable_cube (((hg.continuous.mul (divPart_cont hw hf i)).sub
      (hf.continuous.mul (divPart_cont hw hg i))).comp unbox_cont)
end
end HeatKernel.ClassicalGroups
