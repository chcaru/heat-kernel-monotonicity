/-
Translation by a coweight respects the full equivalence relation in polar coordinates.
-/
import PolarHeat.CoweightIsotropy

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} {U V A B : H →L[ℝ] H} {v w : T}

open Set Module Harmonic
variable {F : Submodule ℝ T} [FiniteDimensional ℝ T] (h : M.Flat F)

open Harmonic.Alcove
variable {z : F}

omit [FiniteDimensional ℝ T] in
theorem shifted_stabilizer {a : T} (hu : U ∈ (M.fullK.component.atPoint (M.point a)).carrier) :
    star (M.travel a) * U * M.travel a ∈ M.fullK.component.carrier := by
  let D := M.fullK.component.atPoint (M.point a)
  let g := fun W : H →L[ℝ] H => star (M.travel a) * W * M.travel a
  have hc : IsPreconnected D.carrier := (M.fullK.component.fixing (M.point a)).conn
  have hi : IsPreconnected (g '' D.carrier) := hc.image _ (by unfold g; fun_prop)
  have h1 : 1 ∈ g '' D.carrier := ⟨1,D.one,by simp [g,(M.unitary (M.travel_mem a)).2]⟩
  refine hi.subset_connectedComponentIn (F := M.K) h1 ?_ ⟨U,hu,rfl⟩
  rintro _ ⟨W,hw,rfl⟩
  have hW := M.fullK.component.point hw
  have ht := M.travel_mem a
  refine ⟨M.mul (M.mul (M.inv ht) (M.fullK.component.subset hW.1).1) ht,?_⟩
  change (star (M.travel a) * W * M.travel a) M.o = M.o
  rw [mul_apply_eq_comp,mul_apply_eq_comp]
  change star (M.travel a) (W (M.point a)) = _
  rw [hW.2]
  change star (M.travel a) (M.travel a M.o) = _
  rw [← mul_apply_eq_comp,(M.unitary ht).2]
  rfl

variable [DiscreteTopology (M.periods h)] [IsZLattice ℝ (M.periods h)]
    [Fintype (M.Root F)] (p : CentralForm (M.roots h) (M.periods h))
include p

theorem shifted_fixed (hz : z ∈ coweights (M.roots h)) {a : F}
    (hu : U ∈ (M.fullK.component.atPoint (M.point a)).carrier) :
    U (M.point (a+z : F)) = M.point (a+z : F) := by
  have he := coweight_fixed h p hz (shifted_stabilizer hu)
  have hm := congrArg (M.travel a) he
  rw [← mul_apply_eq_comp,← mul_assoc,← mul_assoc,
    (M.unitary (M.travel_mem a)).1,one_mul,mul_apply_eq_comp] at hm
  rw [Submodule.coe_add,M.point_add (h.abelian _ a.2 _ z.2)]
  exact hm

theorem shifted_relation (hz : z ∈ coweights (M.roots h)) (a b : F)
    (hu : U ∈ M.fullK.component.carrier) (he : U (M.point b) = M.point a) :
    U (M.point (b+z : F)) = M.point (a+z : F) := by
  obtain ⟨W,hw,hn⟩ := Slice.endpoint_adjust h hu a b he
  let g : group (M.roots h) := ⟨_,(Slice.pole M F).weyl_normalizer h hn⟩
  have hm := p.lower (modulo (Dynkin.arrangement p (M.weyl h)) g hz)
  have hK := (M.fullK.component.normalizer F).subset hn
  have hb : g.val b - a ∈ M.periods h := by
    apply (M.period_diff h _ _).mpr
    change M.point (M.action (W * U) b) = _
    rw [M.point_action hK,mul_apply_eq_comp,he,(M.fullK.component.point hw).2]
  have ht : g.val (b+z) - (a+z) ∈ M.periods h := by
    rw [map_add,add_sub_add_comm]
    exact (M.periods h).add_mem hb hm
  have hh := (M.period_diff h _ _).mp ht
  change M.point (M.action (W * U) (b+z : F)) = _ at hh
  rw [M.point_action hK,mul_apply_eq_comp] at hh
  have hf := M.fullK.component.point hw
  apply_fun (star W) at hh
  rw [← mul_apply_eq_comp,M.fullK.component.left hf.1] at hh
  exact hh.trans (shifted_fixed h p hz ((M.fullK.component.atPoint (M.point a)).inv hw))

end SymmetricPair
end
end PolarHeat
