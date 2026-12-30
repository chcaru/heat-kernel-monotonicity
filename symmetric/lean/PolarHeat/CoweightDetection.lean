/-
All points fixed under the connected stabilizer are coweight points. The pole symmetry inverts the translations.
-/
import PolarHeat.CoweightIsometry
import PolarHeat.LeafReflection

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

omit [CompactSpace X] [Fintype (M.Root F)] [DiscreteTopology (M.periods h)]
    [IsZLattice ℝ (M.periods h)] in
theorem integral_of_fixed (he : ∀ k : M.Rot, q.move k.val (q.chart F z) = q.chart F z) :
    z ∈ coweights (M.roots h) := by
  intro i
  obtain ⟨w,hw,hn⟩ := M.witness i
  let A := M.rotationGen h i w
  have ha := M.rotation_mem h i w
  have hc : (fun t => flow A t (M.point z)) = fun _ => M.point z := by
    funext t
    have hU := M.fullK.path (M.K_path ha) t
    have h' := congrArg q.b (he ⟨_,hU⟩)
    rw [q.action (M.K_path ha t).1,chart,q.image] at h'
    exact h'
  have hd : HasDerivAt (fun t => flow A t (M.point z)) (A (M.point z)) 0 := by
    simpa using (init A).clm_apply (hasDerivAt_const (0:ℝ) (M.point z))
  rw [hc] at hd
  have ht : M.rotationGen h i w (M.point z) = 0 :=
    hd.unique (hasDerivAt_const (0:ℝ) _)
  rw [M.generator_endpoint h i hw z,smul_eq_zero] at ht
  have hs : Real.sin ⟪M.weight h i,z⟫ = 0 := by
    apply ht.resolve_right
    intro hz
    have hi := congrArg (fun u : H => star (M.travel z) u) hz
    rw [← mul_apply_eq_comp,(M.unitary (M.travel_mem z)).2,map_zero] at hi
    exact hn (M.faithful (by simp only [map_zero];exact hi))
  obtain ⟨k,hk⟩ := Real.sin_eq_zero_iff.mp hs
  refine ⟨k,?_⟩
  rw [real_inner_comm]
  apply mul_left_cancel₀ Real.pi_ne_zero
  rw [M.pairing,← hk,mul_comm]

omit [CompactSpace X] [Fintype (M.Root F)] [DiscreteTopology (M.periods h)]
    [IsZLattice ℝ (M.periods h)] in
theorem central_point (he : ∀ k : M.Rot, q.move k.val x = x) :
    ∃ z ∈ coweights (M.roots h), q.chart F z = x := by
  obtain ⟨k,v,hv⟩ := q.pose_surj h x
  have ht : q.chart F v = x := (q.move k.val).injective (hv.trans (he k).symm)
  exact ⟨v,q.integral_of_fixed h (by rw [ht];exact he),ht⟩

include p in
omit [CompactSpace X] in
theorem invert_move (hz : z ∈ coweights (M.roots h)) (x : X) :
    q.move M.S (q.centralMove h z x) = q.centralMove h (-z) (q.move M.S x) := by
  obtain ⟨k,a,rfl⟩ := q.pose_surj h x
  have he (v : F) : q.move M.S (q.pose k v) = q.pose k (-v) := by
    have hu := M.fullK.component.subset k.2
    rw [pose,pose,← q.mul M.symmetry hu.1,← (M.natural hu.1 hu.2).eq,
      q.mul hu.1 M.symmetry,q.reverse_exp,Submodule.coe_neg]
  rw [q.shift_pose h p hz,he,he,q.shift_pose h p (Submodule.neg_mem _ hz),neg_add]

end Orbit
end SymmetricPair
end
end PolarHeat
