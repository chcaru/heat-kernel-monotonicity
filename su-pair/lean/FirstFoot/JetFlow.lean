/-
Velocity and acceleration at a simple moving zero of either partner.
-/
import FirstFoot.JetHirota

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Jets

open IntegerLaw Laurent Contour RayCount Sampling

structure Along (P : ℝ → Jet) (k : Jet) (v t : ℝ) : Prop where
  a : HasDerivAt (fun s => (P s).a) (k.a+v*(P t).b) t
  b : HasDerivAt (fun s => (P s).b) (k.b+v*(P t).c) t
  c : HasDerivAt (fun s => (P s).c) (k.c+v*(P t).d) t

/-- The two equations for moving jets in a single orientation.
The time jets need only exist at the time under consideration. -/
def Flow (σ : ℝ) (P Q : ℝ → Jet) (v : ℝ → ℝ) : Prop :=
  ∀ t, 0 < t → ∃ k l, Along P k (v t) t ∧ Along Q l (v t) t ∧ Hirota σ (P t) (Q t) k l

variable {P Q : ℝ → Jet} {v : ℝ → ℝ} {σ u r t f : ℝ} {k l : Jet}

theorem Flow.swap (h : Flow σ P Q v) : Flow (-σ) Q P v := by
  intro s hs
  obtain ⟨c,d,hc,hd,H⟩ := h s hs
  exact ⟨d,c,hd,hc,H.swap⟩

theorem Along.zero (h : Along P k (v t) t) (ht : 0 < t)
    (hz : ∀ s, 0 < s → (P s).a = 0) :
    k.a = -v t*(P t).b := by
  have ha : HasDerivAt (fun _ : ℝ => (0:ℝ)) (k.a+v t*(P t).b) t :=
    h.a.congr_of_eventuallyEq ((eventually_gt_nhds ht).mono fun s hs => (hz s hs).symm)
  have e := ha.unique (hasDerivAt_const t (0:ℝ))
  linear_combination e

def rate (σ : ℝ) (p q : Jet) : ℝ := σ*(p.c / p.b - 2*(q.b / q.a))

theorem Hirota.accel (h : Hirota σ (P t) (Q t) k l)
    (hs : σ^2 = 1) (hp : (P t).Root u f) (hp' : (P t).b ≠ 0)
    (hq : (Q t).b = r*(Q t).a) (hq' : (Q t).a ≠ 0)
    (hP : Along P k (v t) t) (hQ : Along Q l (v t) t) (hk : k.a = -v t*(P t).b) :
    HasDerivAt (fun s => rate σ (P s) (Q s)) f t := by
  have he := h.eliminate hp hp' hq hq' hk
  have d := ((hP.c.fun_div hP.b hp').fun_sub
    ((hQ.b.fun_div hQ.a hq').const_mul 2)).const_mul σ
  unfold rate
  convert d using 1 <;> try rfl
  rw [hp.2.1,hq] at he ⊢
  field_simp
  linear_combination -σ*he - f*(P t).b*(Q t).a*hs

end Jets

end
end HeatKernel.FirstFoot
