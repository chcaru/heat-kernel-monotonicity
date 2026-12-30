/-
Normalized exchanges for a pair of long-root lines.
-/
import PolarHeat.ShortSumExchange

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

lemma sum (hij : i ≠ j) (hu : u ∈ M.rootSpace (X i+X j)) (hn : ‖u‖^2*r = 2) :
    M.Exchange (X i+X j) (X i) (X j) u :=
  M.sum_exchange d.flat d.pos d.gap (d.size i) (d.size j) (d.ortho hij) hu hn

lemma difference (hij : i ≠ j) (hu : u ∈ M.rootSpace (X i-X j)) (hn : ‖u‖^2*r = 2) :
    M.Exchange (X i-X j) (X i) (X j) u := by
  rw [sub_eq_add_neg] at hu ⊢
  have he := M.sum_exchange d.flat d.pos d.gap (d.size i)
    (show ‖-X j‖^2 = r by rw [norm_neg,d.size])
    (by rw [inner_neg_right,d.ortho hij,neg_zero]) hu hn
  exact ⟨fun v hv => by simpa only [M.root_neg] using he.left v hv,
    fun v hv => he.right v (by rwa [M.root_neg]),he.twice,
    fun v hv => he.reverse v (by rwa [M.root_neg])⟩

end ThreeAxes

end SymmetricPair
end
end PolarHeat
