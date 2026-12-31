/-
A canonical projection to the zero level of the height coordinate, with the Pythagorean identity.
-/
import PolarHeat.TranslationLevels

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace Hadamard
variable {D : ℝ} {f : A ≃ᵢ A} {x y z q : A} {t : ℝ}

lemma transverse_comm (f : A ≃ᵢ A) (D : ℝ) (o x y : A) :
    transverse f D o x y = transverse f D o y x := by
  rw [transverse,transverse,dist_comm]
  ring

lemma same_height {o : A} (ha : height f D o x = height f D o y)
    (he : ∀ z, transverse f D o z x = transverse f D o z y) : x = y := by
  have h := he x
  rw [transverse,transverse,ha,dist_self,sub_self] at h
  exact dist_eq_zero.mp (by nlinarith only [h])

abbrev Level (f : A ≃ᵢ A) (D : ℝ) (o : A) :=
  {x : A // height f D o x = 0}

lemma Shift.data (h : Comparison A) (w : Shift f D) (o : A) :
    ∃ p : A → Level f D o, (∀ x y, transverse f D o x (p y) = transverse f D o x y) ∧
      (∀ y, p (f y) = p y) ∧
      ∀ x y, dist x y^2 = (height f D o x - height f D o y)^2 + dist (p x) (p y)^2 := by
  choose q a b using fun y => w.level h o y 0
  let p : A → Level f D o := fun x => ⟨q x,a x⟩
  refine ⟨p,fun x y => b y x,fun y => ?_,fun x y => ?_⟩
  · apply Subtype.ext
    apply same_height (f := f) (D := D) (o := o) ((a _).trans (a _).symm)
    intro z
    exact (b _ _).trans ((w.invariant h o z y).trans (b _ _).symm)
  have he : transverse f D o (q x) (q y) = transverse f D o y x := by
    rw [b,transverse_comm,b]
  rw [transverse,transverse,a,a,dist_comm y x] at he
  change _ = _ + dist (q x) (q y)^2
  linarith only [he]

end Hadamard

end
end PolarHeat.Riemann
