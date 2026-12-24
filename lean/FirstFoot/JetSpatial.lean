/-
Horizontal differentiation through order four, including uniqueness.
-/
import FirstFoot.JetPath

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Jets

open IntegerLaw Laurent Contour RayCount Sampling

structure Spatial (P : ℝ → Jet) : Prop where
  a : ∀ x, HasDerivAt (fun y => (P y).a) (P x).b x
  b : ∀ x, HasDerivAt (fun y => (P y).b) (P x).c x
  c : ∀ x, HasDerivAt (fun y => (P y).c) (P x).d x
  d : ∀ x, HasDerivAt (fun y => (P y).d) (P x).e x

namespace Spatial

variable {P Q : ℝ → Jet}

theorem same {f g : ℝ → ℝ} {x a b : ℝ} (hf : HasDerivAt f a x) (hg : HasDerivAt g b x)
    (he : ∀ y, f y = g y) : a = b :=
  (hf.congr_of_eventuallyEq (Eventually.of_forall fun y => (he y).symm)).unique hg

theorem unique (h : Spatial P) (k : Spatial Q) (ha : ∀ x, (P x).a = (Q x).a) : P = Q := by
  have hb (x : ℝ) := same (h.a x) (k.a x) ha
  have hc (x : ℝ) := same (h.b x) (k.b x) hb
  have hd (x : ℝ) := same (h.c x) (k.c x) hc
  have he (x : ℝ) := same (h.d x) (k.d x) hd
  funext x
  rw [show P x = ⟨(P x).a,(P x).b,(P x).c,(P x).d,(P x).e⟩ by rfl,
    ha,hb,hc,hd,he]

theorem mul (p : Spatial P) (q : Spatial Q) : Spatial (fun x => (P x).mul (Q x)) := by
  constructor <;> intro x
  · exact (p.a x).fun_mul (q.a x)
  · exact (((p.b x).fun_mul (q.a x)).fun_add
      ((p.a x).fun_mul (q.b x))).congr_deriv (by dsimp [Jet.mul]; ring)
  · refine ((((p.c x).fun_mul (q.a x)).fun_add
      (((p.b x).const_mul 2).fun_mul (q.b x))).fun_add
        ((p.a x).fun_mul (q.c x))).congr_deriv ?_
    dsimp [Jet.mul]
    ring
  refine (((((p.d x).fun_mul (q.a x)).fun_add
    (((p.c x).const_mul 3).fun_mul (q.b x))).fun_add
      (((p.b x).const_mul 3).fun_mul (q.c x))).fun_add
        ((p.a x).fun_mul (q.d x))).congr_deriv ?_
  dsimp [Jet.mul]
  ring

theorem exponential (b s : ℝ) :
    Spatial (fun x => Jet.exponential (b*exp (s*x)) s) := by
  have he (x : ℝ) := (((hasDerivAt_id' x).const_mul s).exp).const_mul b
  constructor <;> intro x
  · exact (he x).congr_deriv (by dsimp [Jet.exponential]; ring)
  · exact ((he x).const_mul s).congr_deriv (by dsimp [Jet.exponential]; ring)
  · exact ((he x).const_mul (s^2)).congr_deriv (by dsimp [Jet.exponential]; ring)
  · exact ((he x).const_mul (s^3)).congr_deriv (by dsimp [Jet.exponential]; ring)

end Spatial

end Jets

end
end HeatKernel.FirstFoot
