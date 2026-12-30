/-
Reduce a compact normalizer assertion to self-links by a finite covering over the moving sphere.
-/
import PolarHeat.LinkQuotient
import PolarHeat.NormalizerCosets
import PolarHeat.CoverSection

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

variable {M} {E X I : Type} [TopologicalSpace E] [TopologicalSpace X]
namespace Frames
variable (p : M.Frames E X) {a b c : E}

variable [T2Space X] (D : M.Isotropy)
  (hd : IsCompact (p.N.carrier \ D.carrier))
  (hs : ∀ {a U}, p.Link a a U → U ∈ D.carrier)

def subgroupRule (hd : IsCompact (p.N.carrier \ D.carrier))
    (hs : ∀ {a U}, p.Link a a U → U ∈ D.carrier) : p.Rule where
  ok _ _ U := U ∈ D.carrier
  self h := hs h
  symm _ h := D.inv h
  mul _ _ h k := D.mul h k
  yes := p.compact.inter_right (D.compact.isClosed.preimage continuous_snd)
  no := by
    have he : {z ∈ p.links | z.2 ∉ D.carrier} =
        p.links ∩ Prod.snd ⁻¹' (p.N.carrier \ D.carrier) := by
      ext z
      exact ⟨fun h => ⟨h.1,(show p.Link _ _ _ from h.1).normal,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩
    rw [he]
    exact p.compact.inter_right (hd.isClosed.preimage continuous_snd)

variable (onto : Function.Surjective p.proj)
    (turn : ∀ a U, U ∈ p.N.carrier → ∃ b, p.Link a b U)

include hs hd onto turn in
theorem subgroup_sheets (d : p.N.Representatives D I) (x : X) :
    let r := p.subgroupRule D hd hs
    ∃ u : I → E, (∀ i, p.proj (u i) = x) ∧ (∀ i j, r.relation (u i) (u j) → i = j) ∧
    (∀ a, p.proj a = x → ∃ i, r.relation (u i) a) := by
  obtain ⟨a,rfl⟩ := onto x
  choose u hu using fun i => turn a _ (d.mem i)
  let r := p.subgroupRule D hd hs
  refine ⟨u,fun i => (hu i).same.symm,?_,?_⟩
  · exact fun i j h => d.inj i j ((r.test ((hu i).symm.trans (hu j))).mp h)
  intro b he
  obtain ⟨U,hU⟩ := p.link_exists he.symm
  obtain ⟨i,hi⟩ := d.hits _ hU.normal
  exact ⟨i,(r.test ((hu i).symm.trans hU)).mpr hi⟩

include hs hd onto turn in
theorem subgroup_all [CompactSpace E] [T2Space E] [ConnectedSpace E] (h : Sections X) :
    p.N.carrier ⊆ D.carrier := by
  let I := Quotient (p.N.rightCosets D)
  haveI : Finite I := p.N.cosets_finite D hd
  haveI : Nonempty I := ⟨Quotient.mk _ ⟨1,p.N.one⟩⟩
  let r := p.subgroupRule D hd hs
  let q := r.model I (p.subgroup_sheets D hd hs onto turn (p.N.reps D))
  intro U hu
  obtain ⟨a⟩ := (inferInstance : Nonempty E)
  obtain ⟨b,hb⟩ := turn a U hu
  exact (r.test hb).mp (q.identify h hb.same)
end Frames
end SymmetricPair
end
end PolarHeat
