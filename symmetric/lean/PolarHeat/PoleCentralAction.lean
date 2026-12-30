/-
The central action for the intrinsic polar data at a pole.
-/
import PolarHeat.CentralAction
import PolarHeat.CoweightDetection
import PolarHeat.IsotropyEquivalence
import PolarHeat.PolarCoordinates

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {b : X → H}

open Representation Representation.Full MatrixFlow

namespace Reflections

variable (R : Reflections E X) (h : Full E b)
    {x : X} {A B : H →L[ℝ] H}

variable [FiniteDimensional ℝ H] [CompactSpace X] [IsManifold 𝓘(ℝ,E) ∞ X]
    [IsRiemannianManifold 𝓘(ℝ,E) X]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable (x : X) (v : TangentSpace 𝓘(ℝ,E) x)

variable {F : Submodule ℝ (TangentSpace 𝓘(ℝ,E) x)}
    [FiniteDimensional ℝ (TangentSpace 𝓘(ℝ,E) x)]
    (hf : (R.pair h x).Flat F) [Fintype ((R.pair h x).Root F)]

open Harmonic.Alcove

include hf in
theorem pole_center {y : X} (hy : ∀ u ∈ connectedIsotropy R.s x, u y = y) :
    ∃ z ∈ coweights ((R.pair h x).roots hf), (R.orbit h x).chart F z = y := by
  let d := fun a : X => dist y a
  have hd : PoleInvariant R.s x d := by
    intro u hu a
    have hs : connectedIsotropy R.s x ⊆
        {v | ∃ e ∈ transvections R.s, e x = x ∧ v = e} := connectedComponentIn_subset _ _
    obtain ⟨e,_,_,rfl⟩ := hs hu
    have he : e y = y := hy _ hu
    exact (show dist y (e a) = dist y a from by
      simpa only [he] using e.dist_eq y a)
  apply (R.orbit h x).central_point hf
  intro k
  have hi := (R.isotropy_iff h x hf (show Continuous d by unfold d;fun_prop)).mp hd k y
  exact (dist_eq_zero.mp (hi.trans (dist_self y))).symm

set_option maxHeartbeats 600000 in
def central_action :
    CentralAction ((R.pair h x).roots hf) ((R.pair h x).periods hf) ((R.orbit h x).chart F)
      R.s := by
  let M := R.pair h x
  let q := R.orbit h x
  let g := R.metricRoots h x hf
  haveI := g.discrete
  haveI := g.full
  let p := R.central h x hf
  refine ⟨p,q.centralMove hf,fun _ => q.move_isometry hf p,fun _ => q.shift_chart hf p,
    q.zero_move hf p,fun _ ha _ hb => q.add_move hf p ha hb,
    fun _ ha _ hb => q.move_eq hf p ha hb,?_,?_⟩
  · intro z hz a y
    have hc (y) : R.s x (q.centralMove hf z y) = q.centralMove hf (-z) (R.s x y) := by
      have hi := q.invert_move hf p hz y
      change h.move (h.rep (R.s x)) _ = q.centralMove hf (-z) (h.move (h.rep (R.s x)) y) at hi
      rwa [h.move_rep] at hi
    obtain ⟨v,rfl,_⟩ := q.shortest a
    let U := q.move (M.travel v)
    obtain ⟨w,rfl⟩ := U.surjective y
    have hn (t) : U (R.s x t) = R.s (q.exp v) (U t) := by
      have he : U x = q.exp v := q.shift_pole v
      rw [← he]
      exact R.metric.equivariant R.joined U x t
    have hm (z : F) (hz : z ∈ coweights (M.roots hf)) (w) :
        q.centralMove hf z (U w) = U (q.centralMove hf z w) := q.commute_move hf p hz _ _
    rw [hm _ hz,← hn,← hn,hc,hm _ (Submodule.neg_mem _ hz)]
  intro y hy
  apply R.pole_center h x hf
  have h0 : (R.orbit h x).chart F 0 = x := (R.orbit h x).zero
  rwa [h0] at hy

end Reflections

end
end PolarHeat.Riemann
