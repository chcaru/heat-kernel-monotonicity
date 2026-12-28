/-
Compactness, topology and the faithful pair of representations.
-/
import SpinCover.SpinGroup

open Finset Real Filter
open scoped Topology ContDiff

namespace HeatKernel.Spin
noncomputable section

open HeatKernel.ClassicalGroups HeatKernel.ClassicalGroups.Polar
open scoped ComplexConjugate InnerProductSpace

variable {n : ℕ} {i j : Fin n}

theorem closed_spin : IsClosed ((spinGroup n : Subgroup (Pair n)) : Set (Pair n)) := by
  change IsClosed ({g : Pair n | ∀ i, rep g.2 * R i = R i * rep g.2} ∩
    {g : Pair n | ∀ x, rep g.2 * gamma x = gamma (rep g.1 x) * rep g.2})
  have h1 : Continuous (fun g : Pair n => rep g.1) := rep_continuous.comp continuous_fst
  have h2 : Continuous (fun g : Pair n => rep g.2) := rep_continuous.comp continuous_snd
  rw [Set.setOf_forall,Set.setOf_forall]
  exact (isClosed_iInter fun i => isClosed_eq (h2.mul continuous_const)
    (continuous_const.mul h2)).inter
    (isClosed_iInter fun x => isClosed_eq (h2.mul continuous_const)
      ((gamma.continuous_of_finiteDimensional.comp (h1.clm_apply continuous_const)).mul h2))

instance compact : CompactSpace (GroupEl n) :=
  isCompact_iff_compactSpace.mp closed_spin.isCompact

instance secondCountable : SecondCountableTopology (GroupEl n) :=
  (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ spinGroup n)).secondCountableTopology

instance separated : T2Space (GroupEl n) :=
  (Topology.IsEmbedding.subtypeVal (p := fun x => x ∈ spinGroup n)).t2Space

@[fun_prop] theorem cover_cont : Continuous (cover (n := n)) :=
  continuous_fst.comp continuous_subtype_val

@[fun_prop] theorem blade_cont : Continuous (blade (n := n)) :=
  continuous_snd.comp continuous_subtype_val

theorem ext {g h : GroupEl n} (hc : cover g = cover h) (hb : rep (blade g) = rep (blade h)) :
    g = h := Subtype.ext (Prod.ext hc (rep_injective hb))

abbrev PairOp (n : ℕ) := Op (Plane n) × Op (AlgebraSpace n)

def embed : GroupEl n →* PairOp n where
  toFun g := (rep (cover g),rep (blade g))
  map_one' := rfl
  map_mul' _ _ := rfl

theorem faithful : Function.Injective (embed (n := n)) := by
  intro g h he
  exact ext (rep_injective (congrArg Prod.fst he)) (congrArg Prod.snd he)

@[fun_prop] theorem embed_cont : Continuous (embed (n:=n)) :=
  (rep_continuous.comp cover_cont).prodMk (rep_continuous.comp blade_cont)

theorem embedding : Topology.IsEmbedding (embed (n:=n)) :=
  (embed_cont.isClosedEmbedding faithful).isEmbedding
end
end HeatKernel.Spin
