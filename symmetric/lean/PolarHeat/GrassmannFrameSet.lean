/-
The Stiefel quotient and its distance specified exclusively by matrices.
-/
import PolarHeat.GrassmannSame

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.ThreePlane
noncomputable section

variable {s : ℕ} {A B : Full s} {X Y : Tangent s}

variable {U W : Type} [MetricSpace U] [MetricSpace W]
    {T : Type} [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
    {e : T ≃ₗ[ℝ] Tangent s} {p : T → U} {r : ℝ}
    {A B C : Frame s}

abbrev Ordered (s : ℕ) := {A : Frame s // Stiefel A}

def ordered (X : Tangent s) : Ordered s := ⟨point X,point_stiefel X⟩

lemma Same.refl (a : Stiefel A) : Same A A := ⟨rfl, by rw [a,det_one]⟩

lemma Same.symm (h : Same A B) : Same B A := by
  refine ⟨h.1.symm,?_⟩
  rw [← Matrix.det_transpose,transpose_mul,transpose_transpose,h.2]

lemma Same.trans (a : Stiefel A) (b : Stiefel B) (c : Stiefel C)
    (h : Same A B) (k : Same B C) : Same A C := by
  obtain ⟨R,hr,rfl⟩ := (Same.action a b).mp h
  obtain ⟨S,hs,rfl⟩ := (Same.action b c).mp k
  exact (Same.action a c).mpr ⟨R*S,mul_mem hr hs,(Matrix.mul_assoc _ _ _).symm⟩

structure Framed (r : ℝ) (P : Ordered s → U) : Prop where
  positive : 0 < r
  onto : Function.Surjective P
  orbits : ∀ a b, P a = P b ↔ Same a.val b.val
  sections : ∀ A : Ordered s, ∃ X : Tangent s, Same (point X) A.val
  distance : ∀ X Y : Tangent s, IsLeast {l : ℝ | ∃ Z : Tangent s,
    Same (frame (motion X * motion Z)) (point Y) ∧ l = length r Z}
      (dist (P (ordered X)) (P (ordered Y)))

end
end PolarHeat.ThreePlane
