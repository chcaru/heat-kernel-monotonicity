/-
The rotation from one leaf to the other matches the short vectors transported from the common axis.
-/
import PolarHeat.StringComposition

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

theorem transfer (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hu : u ∈ M.rootSpace (X i+X k)) (hn : ‖u‖^2*r = 2)
    (hv : v ∈ M.rootSpace (X j+X k)) (hm : ‖v‖^2*r = 2) :
    ∃ z ∈ M.rootSpace (X i-X j), ‖z‖^2*r = 2 ∧
      ∀ w ∈ M.rootSpace (X k), M.spin (X i-X j) z (M.spin (X j+X k) v w) =
        M.spin (X i+X k) u w := by
  have q := d.triangle_string hij hik hjk
  have h₀ := q.into hu hv
  rw [add_sub_add_right_eq_sub] at h₀
  refine ⟨_,h₀,?_,fun w hw => ?_⟩
  · rw [q.norm_spin d.flat hu hv (by rwa [d.triangle_dot hij hik hjk]),hm]
  have hc := q.compose hu hv (M.spin (X j+X k) v w)
  have ht := d.sum hjk hv hm
  rwa [add_sub_add_right_eq_sub,d.sum_zero hik hij hjk.symm hu (ht.right _ hw),
    map_zero,ht.reverse _ hw,map_neg,zero_sub,neg_neg] at hc

end ThreeAxes

end SymmetricPair
end
end PolarHeat
