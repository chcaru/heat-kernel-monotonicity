/-
Conjugate connected stabilizers and keep track of them at singular limits.
-/
import PolarHeat.CompactStabilizers

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (M : SymmetricPair T H) {U V A B : H →L[ℝ] H} {v w : T}

open Set Module PolarQuotient

theorem action_cont : Continuous (fun p : (H →L[ℝ] H) × T => M.action p.1 p.2) := by
  change Continuous (fun p : (H →L[ℝ] H) × T => M.project (p.1 * M.P p.2 * star p.1))
  fun_prop

variable {M}
namespace Isotropy
variable (G : M.Isotropy)

abbrev atVector (v : T) := (G.stabilizer v).component
abbrev atPoint (y : H) := (G.fixing y).component

theorem vector {v : T} (hu : U ∈ (G.atVector v).carrier) :
    U ∈ G.carrier ∧ M.action U v = v := (G.stabilizer v).sub hu

theorem point {y : H} (hu : U ∈ (G.atPoint y).carrier) :
    U ∈ G.carrier ∧ U y = y := (G.fixing y).sub hu

theorem conjugate (hu : U ∈ G.carrier) (hv : V ∈ (G.atVector v).carrier)
    (hw : M.action U v = w) : U * V * star U ∈ (G.atVector w).carrier := by
  subst w
  let f := fun Z => U * Z * star U
  have hh : IsPreconnected (f '' (G.atVector v).carrier) :=
    (G.stabilizer v).conn.image f (by unfold f; fun_prop)
  refine hh.subset_connectedComponentIn
    ⟨1,(G.atVector v).one,by simp [f,G.right hu]⟩ ?_ ⟨V,hv,rfl⟩
  rintro _ ⟨A,ha,rfl⟩
  obtain ⟨ha,he⟩ := G.vector ha
  refine ⟨G.mul (G.mul hu ha) (G.inv hu),?_⟩
  unfold f
  rw [G.act_mul (G.mul hu ha) (G.inv hu),G.undo hu,G.act_mul hu ha,he]

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [T2Space X]

theorem vector_graph {u : X → T} (hu : Continuous u) :
    IsCompact {z : X × (H →L[ℝ] H) | z.2 ∈ (G.atVector (u z.1)).carrier} := by
  apply compact_identity (F := fun x => (G.stabilizer (u x)).carrier)
    (he := fun x => (G.stabilizer (u x)).one)
  have hc := M.action_cont.comp (continuous_snd.prodMk (hu.comp continuous_fst) :
    Continuous (fun z : X × (H →L[ℝ] H) => (z.2,u z.1)))
  convert
    (isCompact_univ.prod G.compact).inter_right (isClosed_eq hc (hu.comp continuous_fst)) using 1
  ext z
  simp [stabilizer]

theorem point_graph {u : X → H} (hu : Continuous u) :
    IsCompact {z : X × (H →L[ℝ] H) | z.2 ∈ (G.atPoint (u z.1)).carrier} := by
  apply compact_identity (F := fun x => (G.fixing (u x)).carrier)
    (he := fun x => (G.fixing (u x)).one)
  have hc : Continuous (fun z : X × (H →L[ℝ] H) => z.2 (u z.1)) := by fun_prop
  convert (isCompact_univ.prod G.compact).inter_right
    (isClosed_eq hc (hu.comp continuous_fst)) using 1
  ext z
  simp [fixing]
end Isotropy
end SymmetricPair
end
end PolarHeat
