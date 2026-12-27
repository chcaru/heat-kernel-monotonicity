/-
Moving the cut of the bilateral row by one subtracts one from its tilted mean.
-/
import FirstFoot.TiltLaw
import FirstFoot.SlideField

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

variable {n : ℕ} {X : ℤ → ℝ} {z M T : ℝ}

theorem TiltMean.unique {N : ℝ} (h : TiltMean X z M) (k : TiltMean X z N) : M = N := by
  unfold TiltMean at *
  linarith only [h.unique k]

theorem TiltMean.advance (h : TiltMean X z M) : TiltMean (slide 1 X) z (M-1) := by
  unfold TiltMean at *
  have hs := (Equiv.addRight (1:ℤ)).hasSum_iff.mpr h
  refine (hs.sub (hasSum_ite_eq (0:ℤ) (1:ℝ))).congr_fun fun i => ?_
  simp only [Function.comp_apply,Equiv.coe_addRight,tiltTerm,slide]
  split_ifs <;> first | omega | ring

theorem TiltMean.slide {z M : ℝ} (h : TiltMean X z M) (p : ℕ) :
    TiltMean (FirstFoot.slide p X) z (M-p) := by
  induction p with
  | zero =>
    simpa [show FirstFoot.slide 0 X = X by funext i; simp [FirstFoot.slide]] using h
  | succ p ih =>
    have he : FirstFoot.slide (↑(p+1:ℕ)) X = FirstFoot.slide 1 (FirstFoot.slide p X) := by
      funext i; unfold FirstFoot.slide; congr 1; omega
    rw [he,Nat.cast_succ,← sub_sub]
    exact ih.advance

theorem OrderedLift.slide_mean (hr : OrderedLift n T X) (ht : 0 < T) (p : ℕ) (z : ℝ) :
    ((hr.slide p).tilt ht z).mean = (hr.tilt ht z).mean - p :=
  ((hr.slide p).tilt_mean ht z).unique ((hr.tilt_mean ht z).slide p)

end
end HeatKernel.FirstFoot
