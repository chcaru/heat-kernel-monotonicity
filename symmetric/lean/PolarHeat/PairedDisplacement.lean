/-
Intrinsic distances reduce to tangent representatives of the two arc lengths.
-/
import PolarHeat.PairedMap
import PolarHeat.TwoTranslations

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {v w : T} {y : F}

open Module Round Submodule
variable {A B : Submodule ℝ T} {r : ℝ} {E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nonempty (UnitVec A)] [Nonempty (UnitVec B)]
    (f : Round.Frames E A) (g : Round.Frames E B) (u : UnitVec E)

theorem paired_difference (s : M.Summand A) (ho : B ≤ Aᗮ)
    (a : M.Spherical A r) (b : M.Spherical B r)
    (ha : 2 ≤ finrank ℝ A) (hb : 2 ≤ finrank ℝ B) (c d : Pair E) :
    ∃ x ∈ A, ∃ y ∈ B, ‖x‖ = arc r c.1 d.1 ∧ ‖y‖ = arc r c.2 d.2 ∧
      dist (q.paired f g u r c) (q.paired f g u r d) = dist q.o (q.exp (x+y)) := by
  obtain ⟨x,hx,he,hx'⟩ := a.arc f u ha c.1 d.1
  obtain ⟨y,hy,hf,hy'⟩ := b.arc g u hb c.2 d.2
  exact ⟨x,hx,y,hy,hx',hy',s.distance_move q (f.longitude u r c.1).2 (ho (g.longitude u r c.2).2)
    (f.longitude u r d.1).2 (ho (g.longitude u r d.2).2) hx (ho hy) he hf⟩

theorem arc_opposite (r : ℝ) (x y : UnitVec E) : arc r x (opposite y) = r*Real.pi - arc r x y := by
  simp only [arc,opposite,inner_neg_right,Real.arccos_neg,mul_sub]

end Orbit
end SymmetricPair
end
end PolarHeat
