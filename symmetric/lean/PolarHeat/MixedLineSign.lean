/-
The relative scalar of the two normalized identifications has square one.
-/
import PolarHeat.MixedLineScalar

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

lemma relative_sign (hij : i ≠ j) (hu : u ∈ M.rootSpace (X i+X j)) (hn : ‖u‖^2*r = 2)
    (hv : v ∈ M.rootSpace (X i-X j)) (hm : ‖v‖^2*r = 2) :
    ∃ t : ℝ, t^2 = 1 ∧ ∀ w ∈ M.rootSpace (X j),
      M.spin (X i-X j) v w = t • M.spin (X i+X j) u w := by
  have ep := d.sum hij hu hn
  have em := d.difference hij hv hm
  obtain ⟨t,ht⟩ := d.relative_scalar hij hu hn hv hm
  have he (y) (hy : y ∈ M.rootSpace (X j)) :
      M.spin (X i-X j) v y = -t • M.spin (X i+X j) u y := by
    have ha := congrArg (M.spin (X i+X j) u) (ht y hy)
    rw [ep.twice _ (em.right _ hy),map_smul] at ha
    rw [neg_smul,← ha,neg_neg]
  refine ⟨-t,?_,he⟩
  obtain ⟨w,hw,hw'⟩ := root_vector (M.rootSpace (X j)) (by rw [d.short];exact d.active)
  have hb := em.symm.isometry hw hw
  rw [he w hw,real_inner_smul_left,real_inner_smul_right,ep.symm.isometry hw hw,
    ← mul_assoc,← sq] at hb
  exact mul_right_cancel₀ (inner_self_ne_zero.mpr hw') (hb.trans (one_mul _).symm)

end ThreeAxes

end SymmetricPair
end
end PolarHeat
