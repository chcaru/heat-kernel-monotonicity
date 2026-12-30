/-
Orient one of the two mixed lines to agree with a chosen rotation on the other.
-/
import PolarHeat.EqualLengthChoice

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

lemma agree_minus (hij : i ≠ j) (hu : u ∈ M.rootSpace (X i+X j)) (hn : ‖u‖^2*r = 2) :
    ∃ v ∈ M.rootSpace (X i-X j), ‖v‖^2*r = 2 ∧
      ∀ w ∈ M.rootSpace (X j), M.spin (X i-X j) v w = M.spin (X i+X j) u w := by
  obtain ⟨v,hv,hm⟩ := M.of_length (by rw [d.minus hij];decide) d.pos 2 two_pos
  obtain ⟨t,ht,he⟩ := d.relative_sign hij hu hn hv hm
  exact ⟨_,(M.rootSpace _).smul_mem t hv,by rwa [scaled_length t ht],fun w hw => by
    rw [M.spin_scale,he _ hw,smul_smul,← sq,ht,one_smul]⟩

lemma agree_plus (hij : i ≠ j) (hv : v ∈ M.rootSpace (X i-X j)) (hm : ‖v‖^2*r = 2) :
    ∃ u ∈ M.rootSpace (X i+X j), ‖u‖^2*r = 2 ∧
      ∀ w ∈ M.rootSpace (X j), M.spin (X i+X j) u w = M.spin (X i-X j) v w := by
  obtain ⟨u,hu,hn⟩ := M.of_length (by rw [d.plus hij];decide) d.pos 2 two_pos
  obtain ⟨t,ht,he⟩ := d.relative_sign hij hu hn hv hm
  exact ⟨_,(M.rootSpace _).smul_mem t hu,by rwa [scaled_length t ht],fun w hw => by
    rw [M.spin_scale,he _ hw]⟩

end ThreeAxes

end SymmetricPair
end
end PolarHeat
