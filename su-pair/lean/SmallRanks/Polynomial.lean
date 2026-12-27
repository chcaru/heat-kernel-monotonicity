/-
Heat evolution of an arbitrary finite class polynomial on the
whole slice. Its positive-time values are the actual Haar integrals.
No assertion about termwise convergence of heat derivatives is needed.
-/
import SmallRanks.Moment
import SmallRanks.Reduction

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open Wronskians

variable {n : ℕ} {X : Slice n} {E U : Scalar} {hn : 0 < n}
    {G : Mat n → ℂ} {f : SU n → ℝ}

def Reduction.group (h : Reduction X E) (x y : ℝ) : SU n := diag _ (h.zero x y)

structure Extension (hn : 0 < n) (h : Reduction X E) (f : SU n → ℝ) (U : Scalar) : Prop where
  cont : Continuous (Value U)
  first : ∀ t x y, DifferentiableAt ℝ (fun r => U t r y) x
  second : ∀ t x y, DifferentiableAt ℝ (U t x) y
  consistent : ∀ t x y z, X x y = X x z → U t x y = U t x z
  product : Flat (fun t x y => U t x y * E t x y)
  start : ∀ x y, U 0 x y = f (h.group x y)
  future : ∀ t, 0 < t → ∀ x y, U t x y = action hn f t (h.group x y)

theorem Reduction.point (h : Reduction X E) :
    Differentiable ℝ (fun p : ℝ × ℝ => (h.group p.1 p.2).val) :=
  (Geometric.point_smooth.differentiable (by norm_num)).comp
    (h.smooth.differentiable (by simp))

theorem Reduction.start_mode (h : Reduction X E) (hn : 0 < n) (c : ℂ) (p : Fin n → ℤ) :
    ∃ U, Extension hn h (fun g => (c * chi hn p g.val).re) U := by
  let F := fun a : ℝ × ℝ => (c * chi hn p (h.group a.1 a.2).val).re
  have hf : Differentiable ℝ F := Complex.reCLM.differentiable.comp
    (differentiable_const _ |>.mul (((chi_real_smooth hn p).differentiable
      (by norm_num)).comp h.point))
  refine ⟨fun t x y => exp (-t*casimir p) * F (x,y),?_,?_,?_,?_,h.heat_mode hn c p,?_,?_⟩
  · exact ((continuous_fst.neg.mul continuous_const).rexp).mul (hf.continuous.comp continuous_snd)
  · intro t x y
    exact ((differentiable_const _).mul
      (hf.comp (differentiable_id.prodMk (differentiable_const y)))) x
  · intro t x y
    exact ((differentiable_const _).mul
      (hf.comp ((differentiable_const x).prodMk differentiable_id))) y
  · intro t x y z e
    simp only [F,Reduction.group,MatrixHeat.diag,e]
  · intro x y
    simp [F]
  intro t ht x y
  exact (action_chi hn c p (h.group x y) ht).symm

theorem test_cont (hg : Test hn G) (c : ℂ) :
    Continuous (fun g : SU n => (c * G g.val).re) :=
  Complex.continuous_re.comp (continuous_const.mul (hg.smooth.continuous.comp continuous_subtype_val))

theorem extend_test (h : Reduction X E) (hg : Test hn G) (c : ℂ) :
    ∃ U, Extension hn h (fun g => (c * G g.val).re) U := by
  induction hg generalizing c with
  | zero =>
    refine ⟨fun _ _ _ => 0,continuous_const,fun _ _ _ => differentiableAt_const _,
      fun _ _ _ => differentiableAt_const _,fun _ _ _ _ _ => rfl,?_,?_,?_⟩
    · simp only [zero_mul]; exact .zero
    · simp
    simp [action]
  | mode p => exact h.start_mode hn c p
  | scale d _ ih =>
    simpa only [mul_assoc] using ih (c*d)
  | add hg hh ih ig =>
    obtain ⟨W,hw⟩ := ih c
    obtain ⟨V,hv⟩ := ig c
    simp only [mul_add,Complex.add_re]
    refine ⟨fun t x y => W t x y + V t x y,hw.cont.add hv.cont,
      fun t x y => (hw.first t x y).add (hv.first t x y),
      fun t x y => (hw.second t x y).add (hv.second t x y),
      fun t x y z e => congrArg₂ (· + ·) (hw.consistent t x y z e)
        (hv.consistent t x y z e),?_,?_,?_⟩
    · simp only [add_mul]; exact hw.product.add hv.product
    · simp only [hw.start,hv.start,implies_true]
    intro t ht x y
    rw [hw.future t ht,hv.future t ht,action_add hn (test_cont hg c) (test_cont hh c) ht]

end
end HeatKernel.FirstFoot.SmallRanks
