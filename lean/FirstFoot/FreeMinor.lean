/-
Division by the central product gives the probability mixture and its total mass.
-/
import FirstFoot.FreeBracket

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Pinning.Window

open IntegerLaw Laurent RayCount Contour Sampling

variable {m n r : ℕ} {T a b : ℝ} (w : Window m n r T)

theorem relation (A : Deformation w.P) (hw : w.minor A.B b) :
    Relation w.X w.c A.B w.P (w.Q (b / w.scale)) := by
  have hs := A.summable.1
  have hd := A.summable.2
  refine ⟨A.zero,hs,hd,base_sum _,w.triple.total.probability.summable.mul_left _,fun k => ?_⟩
  have he : w.P + Laurent.D A.B + conv (logarithm w.X w.c) A.B = w.Q (b / w.scale) :=
    divide w.hx w.ht w.hi hs hd (w.triple.H.plus w.triple.V) hw
  rw [← he,Pi.add_apply,Pi.add_apply,show ∀ a b c : ℝ, a+b+c-a-b=c by intros; ring]
  exact Family.expand (F := tail w.X w.c) (all_sum w.hx w.ht w.hi) hs k

theorem mass (A : Deformation w.P) (hw : w.minor A.B b) :
    HasSum (weight w.X w.c A.B) (1-w.eta (b / w.scale)) := by
  have h := (w.relation A hw).total
  rw [w.pin_zero] at h
  exact h

theorem mixture_fraction (A : Deformation w.P) (hb : 0 < b) (hw : w.minor A.B b) :
    w.eta (b / w.scale) ∈ Set.Ioo 0 1 := by
  have h := w.mass A hw
  have hp := h.summable.tsum_pos (fun i => (w.strict_weight A hb hw i).le) 0
    (w.strict_weight A hb hw 0)
  rw [h.tsum_eq] at hp
  exact ⟨mul_pos (div_pos hb w.pos_scale) w.triple.pos,sub_pos.mp hp⟩

theorem extract_Q (a : ℝ) (j : ℤ) :
    extract (exp (w.c-w.Y j)) (w.Q a) = w.eta a * w.vacant j := by
  let q := w.triple
  have he : q.total = q.H.plus (q.V.plus q.R) := by
    rw [TripleLaw.total,plus_swap,plus_assoc]
  have hv : extract (exp (w.c-w.Y j)) q.total.mass =
      w.hy.emptyMass w.ht w.c (q.V.plus q.R) j := by
    rw [he]
    exact vacancy_extract w.hy w.ht w.c _ j
  rw [Q,extract_smul,hv,eta,vacant,OrderedLift.emptyAt]
  change _ = a*q.prob * (_ / (q.H.hit (q.V.plus q.R)))
  rw [q.hitH]
  have hp := q.pos
  field_simp
  rfl

theorem cdf (A : Deformation w.P) (hw : w.minor A.B b) (j : ℤ) :
    HasSum (fun i => weight w.X w.c A.B i * vacancy w.Y (w.X i) j)
      (w.pin A.B j - w.eta (b / w.scale)*w.vacant j) := by
  rw [← w.extract_Q]
  exact (w.relation A hw).cdf w.hx w.ht w.hi w.Y j

end Pinning.Window

end
end HeatKernel.FirstFoot
