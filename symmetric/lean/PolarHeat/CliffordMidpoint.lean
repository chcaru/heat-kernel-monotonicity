/-
A constant-displacement isometry in a CAT(0) space moves each point twice as far on the second iterate.
-/
import PolarHeat.CatComparison

open Filter Set Metric Function
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section

variable {A X : Type} [MetricSpace A] [MetricSpace X]
    {p : A → X} {S : A → A ≃ᵢ A}

namespace Hadamard
variable {D : ℝ} {f : A ≃ᵢ A} {x y z q : A} {t : ℝ}

/-- A Clifford translation of positive displacement. -/
structure Shift (f : A ≃ᵢ A) (D : ℝ) : Prop where
  positive : 0 < D
  moves : ∀ x, dist x (f x) = D

lemma Shift.left (w : Shift f D) (x) : dist (f.symm x) x = D := by
  simpa only [IsometryEquiv.apply_symm_apply] using w.moves (f.symm x)

lemma Shift.twice (w : Shift f D) (h : Comparison A) (x : A) :
    dist x (f (f x)) = 2*D := by
  obtain ⟨q,a,b⟩ := h.between x (f x) (show 1/2 ∈ Icc (0:ℝ) 1 by constructor <;> norm_num)
  have a' : dist x q = dist x (f x)/2 := by linarith only [a]
  have b' : dist q (f x) = dist x (f x)/2 := by linarith only [b]
  have p := h.mid (f q) a' b'
  have u := h.mid (q := f q) (y := f x) (z := f (f x)) x
    (by rw [f.dist_eq,f.dist_eq,a']) (by rw [f.dist_eq,f.dist_eq,b'])
  rw [dist_comm (f q) q,dist_comm (f q) x,f.dist_eq,dist_comm q x,a',w.moves,w.moves] at p
  rw [f.dist_eq,w.moves] at u
  have v := dist_triangle x (f x) (f (f x))
  rw [f.dist_eq,w.moves] at v
  apply le_antisymm (by linarith only [v])
  nlinarith only [u,p,w.positive,dist_nonneg (x := x) (y := f (f x))]

lemma Shift.opposite (w : Shift f D) (h : Comparison A) (x : A) :
    dist (f.symm x) (f x) = 2*D := by
  simpa only [IsometryEquiv.apply_symm_apply] using w.twice h (f.symm x)

end Hadamard

end
end PolarHeat.Riemann
