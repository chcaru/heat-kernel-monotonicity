/-
Each label is positive for the lexicographic choice. Equality up to sign determines its first index.
-/
import PolarHeat.RotationLabels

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

lemma vector_ne (l : Label n k) : vector l ≠ 0 := by
  intro e
  simpa [e] using leading l

lemma unsigned {a b : Label n k} (he : vector a = vector b ∨ vector a = -vector b) :
    first a = first b ∧ vector a = vector b := by
  have hf : first a = first b := by
    rcases lt_trichotomy (first a) (first b) with h|h|h
    · have q := leading a
      rcases he with e|e <;> simp [e,earlier b h] at q
    · exact h
    have q := earlier a h
    rcases he with e|e <;> simp [e,leading b] at q
  refine ⟨hf, he.resolve_right ?_⟩
  intro g
  have q := leading a
  rw [hf,g,inner_neg_left,leading] at q
  norm_num at q

lemma second_eq {s t : Bool} {i j : Fin (n+1)}
    (e : (if s then dualStep n i else -dualStep n i) =
          (if t then dualStep n j else -dualStep n j)) : i = j ∧ s = t := by
  have q := congrArg (fun x => ⟪x,steps n i⟫) e
  by_cases g : i = j
  · subst j
    cases s <;> cases t <;> first | exact ⟨rfl,rfl⟩ | norm_num [dual_pair] at q
  cases s <;> cases t <;> norm_num [dual_pair,Ne.symm g] at q

end
end PolarHeat.RotationGroup
