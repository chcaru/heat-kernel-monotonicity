/-
The sum and difference identify adjacent short spaces in the same way up to scale.
-/
import PolarHeat.ShortPairExchange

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

namespace ThreeAxes
variable {M} (d : M.ThreeAxes X r s)
include d

variable [FiniteDimensional ℝ T]

lemma relative_scalar (hij : i ≠ j) (hu : u ∈ M.rootSpace (X i+X j)) (hn : ‖u‖^2*r = 2)
    (hv : v ∈ M.rootSpace (X i-X j)) (hm : ‖v‖^2*r = 2) :
    ∃ t : ℝ, ∀ w ∈ M.rootSpace (X j),
      M.spin (X i+X j) u (M.spin (X i-X j) v w) = t • w := by
  have hs := (M.axis_string d.pos d.gap (d.size i) (d.size j) (d.ortho hij)).left
  have hd : X i-X j ≠ 0 := by
    intro he
    have ht := d.minus_size hij
    rw [he,norm_zero] at ht
    linarith [d.pos]
  refine M.line_scalar d.flat hs hd hu hv ?_ ?_ (d.plus hij) (d.minus hij)
    (d.nonzero j) (d.twice j) (by rw [d.short];exact d.active) ?_
  · rw [show X i + X j + (X i-X j) = X i+X i by abel]
    exact d.twice i
  · rw [show X i + X j - (X i-X j) = X j+X j by abel]
    exact d.twice j
  exact fun _ hw => (d.sum hij hu hn).left _ ((d.difference hij hv hm).right _ hw)

end ThreeAxes

end SymmetricPair
end
end PolarHeat
