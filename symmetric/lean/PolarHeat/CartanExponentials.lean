/-
Simultaneous motions by exponentials and point symmetries.
-/
import PolarHeat.CartanGraphMotion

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

theorem paired_symmetry : L.Paired R L.S R.S := by
  have h : L.Carries R L.S R.S := by
    intro X Y hx
    rw [L.self_star,R.self_star]
    exact L.graph_symmetry R hx
  exact ⟨L.orthogonal,R.orthogonal,h,by rwa [L.self_star,R.self_star]⟩

def shift (x : T) := NormedSpace.exp (L.P x)
lemma shift_smul (x : T) (t : ℝ) : L.shift (t • x) = flow (L.P x) t := by
  rw [shift,map_smul];rfl

lemma shift_mem (x : T) : L.shift x ∈ unitary (Op H) := by
  rw [shift,← finish];exact (L.skew x).orthogonal 1

lemma shift_neg (x : T) : L.shift (-x) = star (L.shift x) := by
  rw [shift,map_neg,shift,NormedSpace.star_exp,(L.skew x).transpose]

variable {L R} (e : L.SameTriples R)
include e

lemma SameTriples.transports (x : T) : L.Carries R (L.shift x) (R.shift x) := by
  intro U V hu
  rw [shift,shift,← finish,← finish,(L.skew x).flow_star,(R.skew x).flow_star]
  exact stable_flow _ _ _ (fun _ h => e.stable h x) _ _ hu _

theorem SameTriples.moves (x : T) : L.Paired R (L.shift x) (R.shift x) :=
  ⟨L.shift_mem _,R.shift_mem _,e.transports _,by rw [← L.shift_neg,← R.shift_neg];exact e.transports _⟩

end System

end CartanMatrix
end
end PolarHeat
