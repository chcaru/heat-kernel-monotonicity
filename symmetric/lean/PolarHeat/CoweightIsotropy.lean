/-
The full stabilizer orbit of a coweight is finite, and its identity component acts trivially.
-/
import PolarHeat.CoweightSlice
import PolarHeat.ConnectedNormalizer
import PolarHeat.SliceAlignment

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

include h in
theorem adjust_center (hz : z ∈ coweights (M.roots h)) (D : M.Isotropy)
    (sub : (Slice.endpoint h z).group.carrier ⊆ D.carrier) (hu : U ∈ D.carrier) :
    ∃ W ∈ (Slice.endpoint h z).group.carrier, W * U ∈ (D.normalizer F).carrier := by
  let r := Slice.endpoint h z
  refine D.adjust h r.group sub hu ?_
  intro W hw a ha b _ t
  exact r.bracket _ (coweight_full h hz _) _ (r.axis ha) t

variable [DiscreteTopology (M.periods h)] [IsZLattice ℝ (M.periods h)]

theorem finite_center (hz : z ∈ coweights (M.roots h)) :
    ((fun U : H →L[ℝ] H => U (M.point z)) '' M.K).Finite := by
  apply ((M.fullK.finite_action h).image (fun g => M.point (g z))).subset
  rintro _ ⟨U,hu,rfl⟩
  obtain ⟨W,hw,hn⟩ := adjust_center h hz M.fullK
    (fun _ h => M.fullK.component.subset (M.fullK.component.point h).1) (M.K_inv hu)
  have hs := (M.fullK.normalizer F).inv hn
  let A := star (W * star U)
  refine ⟨_,⟨A,hs,rfl⟩,?_⟩
  change M.point (M.action A z) = U (M.point z)
  rw [M.point_action ((M.fullK.normalizer F).subset hs)]
  have he := (M.fullK.component.point ((Slice.endpoint h z).group.inv hw)).2
  simp only [star_mul,star_star,mul_apply_eq_comp,he]

theorem coweight_fixed [Fintype (M.Root F)] (p : CentralForm (M.roots h) (M.periods h))
    (hz : z ∈ coweights (M.roots h)) (hu : U ∈ M.fullK.component.carrier) :
    U (M.point z) = M.point z := by
  obtain ⟨W,hw,hn⟩ := adjust_center h hz M.fullK.component
    (fun _ h => (M.fullK.component.point h).1) (M.fullK.component.inv hu)
  have hs := (M.fullK.component.normalizer F).inv hn
  let g : group (M.roots h) := ⟨_,(Slice.pole M F).weyl_normalizer h hs⟩
  have hm := p.lower (modulo (Dynkin.arrangement p (M.weyl h)) g hz)
  have he := (M.period_diff h _ _).mp hm
  change M.point (M.action (star (W * star U)) z) = _ at he
  rw [M.point_action ((M.fullK.component.normalizer F).subset hs)] at he
  have hh := (M.fullK.component.point ((Slice.endpoint h z).group.inv hw)).2
  simpa only [star_mul,star_star,mul_apply_eq_comp,hh] using he

end SymmetricPair
end
end PolarHeat
