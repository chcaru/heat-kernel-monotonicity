/-
Align the two long-root lines by their actions on the short-root bases.
-/
import PolarHeat.ShortBasisConstruction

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

namespace ShortBasis
variable {M} {f : Fin 3 → Fin s → T} (d : M.ShortBasis X r s f)
include d

structure Alignment (M : SymmetricPair T H) (X : Fin 3 → F) (r : ℝ) (f : Fin 3 → Fin s → T)
    (i j : Fin 3) (u v : T) : Prop where
  ne : i ≠ j
  plus : u ∈ M.rootSpace (X i+X j)
  plus_size : ‖u‖^2*r = 2
  minus : v ∈ M.rootSpace (X i-X j)
  minus_size : ‖v‖^2*r = 2
  p : ∀ a, M.spin (X i+X j) u (f j a) = f i a
  n : ∀ a, M.spin (X i-X j) v (f j a) = f i a

theorem align [FiniteDimensional ℝ T] (hij : i ≠ j) :
    ∃ u v, Alignment M X r f i j u v := by
  obtain ⟨u,hu,hn,he⟩ := d.carry hij
  obtain ⟨v,hv,hm,hg⟩ := d.toThreeAxes.agree_minus hij hu hn
  exact ⟨_,_,hij,hu,hn,hv,hm,he,fun a => (hg _ (d.mem j a)).trans (he a)⟩

end ShortBasis

end SymmetricPair
end
end PolarHeat
