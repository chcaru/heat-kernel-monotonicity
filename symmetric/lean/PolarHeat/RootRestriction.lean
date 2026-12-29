/-
Restrict periods and roots to each de Rham sector in its own induced inner product.
-/
import PolarHeat.FlatLabel
import PolarHeat.RootLattices

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

open PDE

variable {L Q H : Submodule ℤ V} {x y z : V} {r s l m : ℝ}
    {ι : Type} [Fintype ι] {R : ι → Factor V}


open Deck

omit [Fintype ι] in
theorem CentralForm.periods (h : CentralForm R L) : Periods R L (corootSpan R) := by
  refine ⟨h.nonzero,h.positive,h.distinct,fun z hz i => h.upper i z hz,h.lower,?_,?_⟩
  · intro i
    convert (coroot_le.mp (le_refl (corootSpan R))) i using 1
    rw [axis,corootOf,smul_smul,div_eq_mul_inv]
  rw [coroot_le]
  intro i
  exact Submodule.subset_span ⟨coroot_le.mp h.lower i,
    Or.inr ⟨i,(block R i).smul_mem _ (linked.refl R i).mem⟩⟩

namespace Deck
def Members (R : ι → Factor V) (S : Submodule ℝ V) := {i // (R i).a ∈ S}

instance membersFinite (R : ι → Factor V) (S : Submodule ℝ V) :
    Fintype (Members R S) := by
  classical
  unfold Members
  infer_instance

def rootsIn (R : ι → Factor V) (S : Submodule ℝ V) (i : Members R S) : Factor S where
  a := ⟨(R i.1).a,i.2⟩
  m := (R i.1).m
  nonneg := (R i.1).nonneg

variable {S : Submodule ℝ V}

omit [Fintype ι] in
theorem central_restrict (h : CentralForm R L) (S : Submodule ℝ V) :
    CentralForm (rootsIn R S) (periodsIn L S) where
  positive i := h.positive i.1
  distinct i j e := Subtype.ext (h.distinct i.1 j.1
    (e.imp (congrArg S.subtype) (congrArg S.subtype)))
  nonzero i e := h.nonzero i.1 (congrArg S.subtype e)
  lower := coroot_le.mpr (fun i => coroot_le.mp h.lower i.1)
  upper i z hz := h.upper i.1 z hz

end Deck
end
end PolarHeat
