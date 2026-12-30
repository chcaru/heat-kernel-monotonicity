/-
Coordinate vectors with first three rows indexed by flat axes. The extra rows are the short-root vectors.
-/
import PolarHeat.ShortShortSum
import PolarHeat.ShortShortDifference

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

def slot (d : M.ShortBasis X r s f) : Fin s := ⟨0,d.active⟩

def core (d : M.ShortBasis X r s f) (i j : Fin 3) : T :=
  - M.spin (X i) (f i d.slot) (f j d.slot)

def entry (d : M.ShortBasis X r s f) (p : Fin 3 ⊕ Fin s) (i : Fin 3) : T :=
  Sum.elim (fun k => d.core k i) (fun t => f i t) p

lemma core_plus (l : Alignment M X r f i j u v) : d.core j i - d.core i j = u := by
  rw [core,core,neg_sub_neg,d.sum_projection l,if_pos rfl,one_smul]

lemma core_minus (l : Alignment M X r f i j u v) : d.core i j + d.core j i = -v := by
  rw [core,core,← neg_add,d.difference_projection l,if_pos rfl,one_smul]

lemma core_split (l : Alignment M X r f i j u v) :
    d.core i j = (-(1/2):ℝ) • (u+v) := by
  have he := d.core_minus l
  rw [← d.core_plus l,show v = -(d.core i j + d.core j i) by rw [he,neg_neg]]
  module

end ShortBasis

end SymmetricPair
end
end PolarHeat
