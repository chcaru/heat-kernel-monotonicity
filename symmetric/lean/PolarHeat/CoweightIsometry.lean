/-
The continuous translations form a free isometric action modulo periods.
-/
import PolarHeat.CoweightTransport
import PolarHeat.ShortComposition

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
theorem add_move (ha : a ∈ coweights (M.roots h)) (hb : b ∈ coweights (M.roots h)) (x : X) :
    q.centralMove h a (q.centralMove h b x) = q.centralMove h (a+b) x := by
  obtain ⟨k,v,rfl⟩ := q.pose_surj h x
  rw [q.shift_pose h p hb,q.shift_pose h p ha,
    q.shift_pose h p ((coweights (M.roots h)).add_mem ha hb),add_assoc,add_comm b a]

omit [CompactSpace X] in
theorem zero_move (x : X) : q.centralMove h 0 x = x := by
  obtain ⟨k,v,rfl⟩ := q.pose_surj h x
  rw [q.shift_pose h p (Submodule.zero_mem _),add_zero]

omit [CompactSpace X] in
theorem move_eq (ha : a ∈ coweights (M.roots h)) (hb : b ∈ coweights (M.roots h)) (x : X) :
    q.centralMove h a x = q.centralMove h b x ↔ a-b ∈ M.periods h := by
  obtain ⟨k,v,rfl⟩ := q.pose_surj h x
  rw [q.shift_pose h p ha,q.shift_pose h p hb,pose,pose,(q.move k.val).injective.eq_iff,
    ← q.inj.eq_iff,q.image,q.image,← M.period_diff h,add_sub_add_left_eq_sub]

omit [CompactSpace X] in
theorem pole_dist (hz : z ∈ coweights (M.roots h)) (x : X) :
    dist (q.centralMove h z q.o) (q.centralMove h z x) = dist q.o x := by
  obtain ⟨k,v,rfl⟩ := q.pose_surj h x
  have he : q.pose k (0:F) = q.o := by
    apply q.inj
    rw [q.pose_image,Submodule.coe_zero,M.point_zero,q.center,(M.fullK.component.subset k.2).2]
  rw [← he,q.shift_pose h p hz,q.shift_pose h p hz,pose,pose,pose,pose,
    IsometryEquiv.dist_eq,IsometryEquiv.dist_eq]
  change dist (q.chart F (0+z)) (q.chart F (v+z)) = dist (q.chart F 0) (q.chart F v)
  rw [q.chart_dist h,q.chart_dist h,add_sub_add_right_eq_sub]

theorem move_isometry (hz : z ∈ coweights (M.roots h)) : Isometry (q.centralMove h z) := by
  apply Isometry.of_dist_eq
  intro x y
  obtain ⟨v,rfl,_⟩ := q.shortest x
  rw [← (q.move (M.travel (-v))).dist_eq (q.centralMove h z _) (q.centralMove h z _),
    ← q.commute_move h p hz,← q.commute_move h p hz,← q.shift_pole v,M.travel_neg,
    q.inverse (M.travel_mem v),q.pole_dist h p hz]
  rw [← (q.move (star (M.travel v))).dist_eq (q.move (M.travel v) q.o) y,
    q.inverse (M.travel_mem v)]

def coweightIso (hz : z ∈ coweights (M.roots h)) : X ≃ᵢ X where
  toFun := q.centralMove h z
  invFun := q.centralMove h (-z)
  left_inv x := by rw [q.add_move h p (Submodule.neg_mem _ hz) hz,neg_add_cancel,q.zero_move h p]
  right_inv x := by rw [q.add_move h p hz (Submodule.neg_mem _ hz),add_neg_cancel,q.zero_move h p]
  isometry_toFun := q.move_isometry h p hz

end Orbit
end SymmetricPair
end
end PolarHeat
