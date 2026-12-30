/-
Connected transvection invariance applies to matrix arcs fixing the pole in a neighborhood of zero.
-/
import PolarHeat.LiftIsometryArc
import PolarHeat.BracketInvariance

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

open SymmetricPair Set
variable {Z : Type} {f : X → Z}

variable [TopologicalSpace Z] [T2Space Z] (hf : Continuous f) (hi : PoleInvariant R.s x f)
include hi

theorem preserves_arc {c : ℝ → H →L[ℝ] H} (hs : ContDiffAt ℝ ∞ c 0) (hc : c 0 = 1)
    (hg : ∀ t, c t ∈ h.group) (ht : ∀ t, h.move (c t) ∈ transvections R.s)
    (hx : ∀ᶠ t in 𝓝 0, h.move (c t) x = x) :
    ∀ᶠ t in 𝓝 0, c t ∈ ((R.orbit h x).preserve hf).carrier := by
  let q := R.orbit h x
  have hh : ∀ᶠ t in 𝓝 0, ContinuousAt (fun u => (h.move (c u) : X → X)) t := by
    filter_upwards [(hs.of_le (m := 1) (by simp)).eventually (by decide)] with t ht'
    apply continuousAt_pi.mpr
    intro y
    exact (q.cont_action y _ (hg t)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within c ht'.continuousAt
        (Eventually.of_forall hg))
  have hu := hi.local_arc (fun t => h.move (c t)) (by simp [hc,h.move_one])
    (hx.mono fun t he => ⟨ht t,he⟩) hh
  filter_upwards [hu,hx] with t hm he
  exact ⟨⟨hg t,(h.move_apply (hg t) x).symm.trans (congrArg b he)⟩,hm⟩
end Reflections

end
end PolarHeat.Riemann
