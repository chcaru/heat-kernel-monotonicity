/-
Choose all distinct classes explicitly and compute the covering degree.
-/
import PolarHeat.ExceptionalPairing
import PolarHeat.FiniteCenter

open Finset Real Filter
open scoped Topology

namespace PolarHeat.Exceptional
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {n : ℕ} {a w : Fin n → V} {r m : ℝ} {x y z q d : V}
    {Q L : Submodule ℤ V} {i j k : Fin n} {ι : Type} [Fintype ι] {R : ι → Factor V}

variable {e : Position n} {l : Row n} {B : List (Row n)}

variable {T : Table n} {u : Row n}

open Harmonic

namespace Diagram
variable (h : Diagram r a) (c : Certified T)
include h c

theorem transversal (e : T.Residues) :
    Transversal (maximal T a) (lattice a)
      (fun i : Fin T.δ.toNat => (i.val:ℤ) • weights T a T.first) := by
  refine ⟨(h.maximal_form c).sub,fun i => Submodule.smul_mem _ _ (weight_mem _ _ _),?_,?_⟩
  · intro z hz
    obtain ⟨k,hk,hk',he⟩ := reduced c.checked e hz
    refine ⟨⟨k.toNat,by omega⟩,?_⟩
    simpa only [Int.toNat_of_nonneg hk] using he
  intro i j hij
  rw [← sub_smul] at hij
  have hm := Int.modEq_iff_dvd.mpr (h.divisible c e _ hij)
  change (j.val:ℤ) % T.δ = i.val % T.δ at hm
  rw [Int.emod_eq_of_lt (by omega) (by omega),Int.emod_eq_of_lt (by omega) (by omega)] at hm
  exact Fin.ext (by omega)

theorem degree (e : T.Residues) :
    Nat.card (maximal T a ⧸ (lattice a).comap (maximal T a).subtype) = T.δ.toNat := by
  rw [← Nat.card_congr (Alcove.classes (h.transversal c e)),Nat.card_fin]

end Diagram

end
end PolarHeat.Exceptional
