/-
Use each unordered pair exactly once, retaining a sign label and the spare-axis labels.
-/
import PolarHeat.LinkFrame
import PolarHeat.ShortRotations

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

abbrev Edges (n : ℕ) := {p : Fin (n+1) × Fin (n+1) // p.1 < p.2}
abbrev Label (n k : ℕ) := (Fin (n+1) × Fin k) ⊕ (Edges n × Bool)

def vector : Label n k → W n
  | .inl p => dualStep n p.1
  | .inr (p,b) => direction p.val.1 p.val.2 b

def planes : Label n k → Bool → Alg (Row n k)
  | .inl p => outerBlade p.1 p.2
  | .inr (p,b) => link k p.val.1 p.val.2 b

def factors (n k : ℕ) (l : Label n k) : Factor (W n) := ⟨vector l, 2, by norm_num⟩

def first : Label n k → Fin (n+1)
  | .inl p => p.1
  | .inr (p,_) => p.val.1

lemma dual_pair (i j : Fin (n+1)) :
    ⟪dualStep n i,steps n j⟫ = if i = j then 1 else 0 :=
  (steps_chart n).toSquare.dual i j

lemma leading (l : Label n k) : ⟪vector l, steps n (first l)⟫ = 1 := by
  rcases l with p|⟨p,b⟩
  · exact (dual_pair p.1 p.1).trans (if_pos rfl)
  cases b <;> simp [first,vector,direction,inner_add_left,dual_pair,p.property.ne']

lemma earlier (l : Label n k) (h : i < first l) : ⟪vector l,steps n i⟫ = 0 := by
  rcases l with p|⟨p,b⟩
  · exact (dual_pair p.1 i).trans (if_neg h.ne')
  have h' : i < p.val.1 := h
  cases b <;> simp [vector,direction,inner_add_left,dual_pair,h'.ne',(h'.trans p.property).ne']

end
end PolarHeat.RotationGroup
