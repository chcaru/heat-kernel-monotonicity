/-
Finite stabilizer ambiguity and connectedness give equivariance under all geodesic translations.
-/
import PolarHeat.CoweightMove

open Filter
open scoped Topology ContDiff RealInnerProductSpace

namespace PolarHeat
noncomputable section

open MatrixFlow

namespace SymmetricPair

variable {T H X : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    {M : SymmetricPair T H} [MetricSpace X]

namespace Orbit

variable (q : M.Orbit X) {U V : H →L[ℝ] H} {x : X} {F : Submodule ℝ T} (h : M.Flat F)

variable [FiniteDimensional ℝ T] {S : Submodule ℝ F} {v w : T} {y : F}

open Set Metric Harmonic Harmonic.Alcove
variable {z a b : F} [CompactSpace X]
    [DiscreteTopology (M.periods h)] [IsZLattice ℝ (M.periods h)]
    [Fintype (M.Root F)] (p : CentralForm (M.roots h) (M.periods h))

include p

omit [CompactSpace X] in
lemma move_pair (hz : z ∈ coweights (M.roots h)) (x : X) :
    ∃ U ∈ M.G, q.b x = U M.o ∧ q.b (q.centralMove h z x) = U (M.point z) := by
  obtain ⟨k,a,rfl⟩ := q.pose_surj h x
  refine ⟨k.val * M.travel a, M.mul (M.fullK.component.subset k.2).1 (M.travel_mem a),
    q.pose_image _ _,?_⟩
  rw [q.shift_pose h p hz,q.pose_image,Submodule.coe_add,M.point_add (h.abelian _ a.2 _ z.2)]
  rfl

omit [CompactSpace X] in
lemma move_finite (hz : z ∈ coweights (M.roots h)) (x : X) :
    (range fun v => star (M.travel v) (q.b (q.centralMove h z (q.move (M.travel v) x)))).Finite := by
  obtain ⟨U,hu,hx,_⟩ := q.move_pair h p hz x
  apply ((finite_center h hz).image U).subset
  rintro _ ⟨v,rfl⟩
  obtain ⟨V,hv,he,hm⟩ := q.move_pair h p hz (q.move (M.travel v) x)
  have ht := M.travel_mem v
  rw [q.action ht,hx] at he
  let W := star U * (star (M.travel v) * V)
  have hw : W ∈ M.K := by
    refine ⟨M.mul (M.inv hu) (M.mul (M.inv ht) hv),?_⟩
    simp only [W,mul_apply_eq_comp,← he]
    rw [← mul_apply_eq_comp (star (M.travel v)) (M.travel v),(M.unitary ht).2]
    change star U (U M.o) = _
    rw [← mul_apply_eq_comp,(M.unitary hu).2]
    rfl
  refine ⟨_,⟨W,hw,rfl⟩,?_⟩
  change U (W (M.point z)) = star (M.travel v) (q.b (q.centralMove h z (q.move (M.travel v) x)))
  rw [← mul_apply_eq_comp,show U * W = star (M.travel v) * V by
    unfold W;rw [← mul_assoc,(M.unitary hu).1,one_mul],hm]
  rfl

theorem commute_move (hz : z ∈ coweights (M.roots h)) (v : T) (x : X) :
    q.centralMove h z (q.move (M.travel v) x) = q.move (M.travel v) (q.centralMove h z x) := by
  have ht : Continuous M.travel := (MatrixFlow.smooth.comp M.P.contDiff).continuous
  have hm : Continuous (fun u => q.move (M.travel u) x) := by
    apply (q.continuous.isClosedEmbedding q.inj).isEmbedding.continuous_iff.mpr
    simp only [Function.comp_def,q.action (M.travel_mem _)]
    exact ht.clm_apply continuous_const
  let g := fun u => star (M.travel u) (q.b (q.centralMove h z (q.move (M.travel u) x)))
  have hg : Continuous g := ht.star.clm_apply (q.continuous.comp ((q.shift_cont h p hz).comp hm))
  haveI := isPreconnected_iff_preconnectedSpace.mp (isPreconnected_range hg)
  haveI : DiscreteTopology (range g) := (q.move_finite h p hz x).isDiscrete.to_subtype
  have he : g v = g 0 := congrArg Subtype.val (show (⟨g v,mem_range_self _⟩ : range g) =
      ⟨g 0,mem_range_self _⟩ from isPreconnected_univ.subsingleton (mem_univ _) (mem_univ _))
  simp only [g,M.travel_zero,star_one,q.move_one] at he
  apply q.inj
  rw [q.action (M.travel_mem v)]
  have hh := congrArg (M.travel v) he
  rw [← mul_apply_eq_comp,(M.unitary (M.travel_mem v)).1] at hh
  exact hh

end Orbit
end SymmetricPair
end
end PolarHeat
