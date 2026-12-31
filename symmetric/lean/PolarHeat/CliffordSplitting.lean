/-
A nonidentity Clifford translation forces an isometric real line factor and acts by translation on it.
-/
import PolarHeat.TranslationProjection

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace Hadamard
variable {D : ℝ} {f : A ≃ᵢ A} {x y z q : A} {t : ℝ}

variable (h : Comparison A) (w : Shift f D)
include h w

theorem Shift.splitting (o : A) :
    ∃ e : A ≃ ℝ × Level f D o,
      (∀ x y, dist x y^2 = dist (e x).1 (e y).1 ^ 2 + dist (e x).2 (e y).2 ^ 2) ∧
      ∀ x, e (f x) = ((e x).1 + D, (e x).2) := by
  obtain ⟨p,hp,hi,hd⟩ := w.data h o
  let g : A → ℝ × Level f D o := fun x => (height f D o x,p x)
  have hg : Function.Bijective g := by
    constructor
    · intro x y e
      have a : height f D o x = height f D o y := congrArg Prod.fst e
      have b : p x = p y := congrArg Prod.snd e
      have d := hd x y
      rw [a,b,sub_self,dist_self] at d
      exact dist_eq_zero.mp (by nlinarith only [d])
    rintro ⟨t,y⟩
    obtain ⟨q,a,b⟩ := w.level h o y.val t
    refine ⟨q,Prod.ext a (Subtype.ext ?_)⟩
    exact same_height ((p q).property.trans y.property.symm)
      (fun x => (hp x q).trans (b x))
  refine ⟨Equiv.ofBijective g hg,fun x y => ?_,fun x => ?_⟩
  · change dist x y ^ 2 = dist (height f D o x) (height f D o y) ^ 2 + dist (p x) (p y) ^ 2
    rw [Real.dist_eq,sq_abs,hd]
  exact Prod.ext (w.rise h o x) (hi x)

end Hadamard

end
end PolarHeat.Riemann
