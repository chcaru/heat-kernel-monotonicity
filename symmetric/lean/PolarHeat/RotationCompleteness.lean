/-
Every elementary skew generator belongs to the flat or its indicated root planes.
-/
import PolarHeat.RecoverSeams
import PolarHeat.RotationRestricted

open Matrix Finset Filter Bundle Manifold
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology ContDiff Manifold

namespace PolarHeat.RotationGroup
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

attribute [local instance] euclidean
open NormedSpace MatrixFlow
variable {U V A B : Mat ι} {x y : SO ι} {u v : Alg ι}

open PDE ClassicalType
variable {n k : ℕ} {i j : Fin (n+1)}

lemma all_planes (n k : ℕ) [Subsingleton (Fin k)] :
    Planes (toral n k) (factors n k) planes := by
  refine ⟨simple n k, vector_ne,fun _ => rfl,toral_commute k,?_,?_,?_⟩
  · rintro (p|⟨p,b⟩)
    · exact outer_frame _ _
    exact link_frame k p.property.ne b
  · rintro (p|⟨p,b⟩) t
    · exact outer_mode _ _ _
    exact link_mode _ _ _ _ _
  intro S d h
  apply blade_span
  rintro (⟨i,a⟩|u) (⟨j,b⟩|v)
  · rcases lt_trichotomy i j with e|e|e
    · exact recover S h e a b
    · subst j
      have g : axis k i ∈ S := toral_single k i ▸ d (EuclideanSpace.single i (Real.sqrt 2))
      cases a <;> cases b
      · simp
      · exact g
      · rw [blade_neg]
        exact S.neg_mem g
      simp
    rw [blade_neg]
    exact S.neg_mem (recover S h e b a)
  · exact h (.inl (i,v)) a
  · rw [blade_neg]
    exact S.neg_mem (h (.inl (j,u)) b)
  rw [Subsingleton.elim u v,blade_self]
  exact S.zero_mem

end
end PolarHeat.RotationGroup
