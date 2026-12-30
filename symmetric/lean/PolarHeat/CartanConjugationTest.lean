/-
Conjugations by paired words agree on all tangent generators in one system exactly when they agree in the other.
-/
import PolarHeat.CartanExponentials

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow SymmetricPair

namespace CartanMatrix

variable {T H G : Type} [NormedAddCommGroup T] [NormedSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [FiniteDimensional ℝ G]

namespace System
variable (L : System T H) (R : System T G)
    {A B : Op H} {C D : Op G} {u v : T}

def Match (A B : Op H) := ∀ x, A * L.P x * star A = B * L.P x * star B
def mirror (A : Op H) := A * L.S * star A

theorem paired_mirror {L : System T H} {R : System T G} (h : L.Paired R A C) :
    L.Paired R (L.mirror A) (R.mirror C) := (h.mul (L.paired_symmetry R)).mul h.inv

lemma mirror_zero : L.mirror 1 = L.S := by simp [mirror]
lemma mirror_mul (A B : Op H) : L.mirror (A*B) = A * L.mirror B * star A := by
  simp only [mirror,star_mul,mul_assoc]

variable {L R} (e : L.SameTriples R)
include e

theorem SameTriples.conjugation (h : L.Paired R A C) (g : L.Paired R B D) :
    L.Match A B ↔ R.Match C D :=
  forall_congr' fun x => e.compare (h.forward (L.graph_mem R x)) (g.forward (L.graph_mem R x))

theorem SameTriples.mirrors (h : L.Paired R A C) :
    L.Match (L.mirror A) L.S ↔ R.Match (R.mirror C) R.S :=
  e.conjugation (paired_mirror h) (L.paired_symmetry R)

end System

end CartanMatrix
end
end PolarHeat
