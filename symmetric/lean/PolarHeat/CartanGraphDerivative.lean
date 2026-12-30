/-
Joint infinitesimal conjugations by odd generators preserve the comparison space.
-/
import PolarHeat.CartanGraphInjective
import PolarHeat.StabilizerDerivation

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

variable {L R} (e : L.SameTriples R)
include e

theorem SameTriples.stable {Z : Op H × Op G} (h : Z ∈ L.graph R) (v : T) :
    (⁅L.P v,Z.1⁆,⁅R.P v,Z.2⁆) ∈ L.graph R := by
  obtain ⟨x,hx⟩ := h
  obtain ⟨y,hy,hz⟩ := e.action hx v
  change ⁅Z.1-L.P x,L.P v⁆ = L.P y at hy
  change ⁅Z.2-R.P x,R.P v⁆ = R.P y at hz
  rw [Bracket.flip,Bracket.sub_right] at hy hz
  refine ⟨-y,?_⟩
  change (⁅L.P v,Z.1⁆ - L.P (-y),⁅R.P v,Z.2⁆ - R.P (-y)) ∈ L.even R
  rw [map_neg,map_neg,← hy,← hz,neg_neg,neg_neg,sub_sub_cancel,sub_sub_cancel]
  exact L.bracket R v x

end System

end CartanMatrix
end
end PolarHeat
