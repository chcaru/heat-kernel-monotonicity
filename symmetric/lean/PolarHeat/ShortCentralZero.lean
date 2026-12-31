/-
The central plane rotation belonging to one short root annihilates every other short-root space.
-/
import PolarHeat.ShortHalfTurn
import PolarHeat.MixedCentralRotation
import PolarHeat.CoordinateTurn

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Module Submodule
variable {F : Submodule ℝ T} {a b c : F} {u z y : T}

variable {r : ℝ} {s : ℕ} {X : Fin 3 → F} {i j k : Fin 3}

namespace ShortSix
variable {M} {f : Fin 3 → Fin 2 → T} (d : M.ShortSix X r f)
include d

variable [FiniteDimensional ℝ T]

lemma central_zero (h : i ≠ j) (t p : Fin 2) (hv : v ∈ M.rootSpace (X j)) :
    M.ad ⁅M.P (f i t),M.P (f i p)⁆ v = 0 := by
  by_cases e : t = p
  · subst p;rw [Bracket.self,ad_eq,Bracket.zero_left,map_zero]
  have he := M.transport_rotation (d.toDoubleAxes.nonzero _) (d.mem i t) (d.mem i p)
    (d.toDoubleAxes.twice i) (half_mem i t) (fun _ => d.half_other h t) hv
  rw [d.half_self,d.half_orthogonal i e,map_neg,Bracket.neg_left,M.ad_neg] at he
  apply smul_right_injective T (two_ne_zero (α := ℝ))
  dsimp only
  rw [two_smul,smul_zero]
  exact eq_neg_iff_add_eq_zero.mp he.symm

lemma commute_on (h : i ≠ j) (t p : Fin 2) (hv : v ∈ M.rootSpace (X j)) :
    M.spin (X i) (f i t) (M.spin (X i) (f i p) v) =
      M.spin (X i) (f i p) (M.spin (X i) (f i t) v) := by
  have he := d.central_zero h t p hv
  rw [← M.gen_pair (d.toDoubleAxes.nonzero _) (d.toDoubleAxes.nonzero _)
    (d.mem i t) (d.mem i p) (d.toDoubleAxes.twice i),M.ad_bracket (M.gen_mem ..) (M.gen_mem ..)] at he
  exact sub_eq_zero.mp he

end ShortSix

end SymmetricPair
end
end PolarHeat
