/-
The differential criterion already forces involutivity. Compactness gives a common radius of uniqueness.
-/
import PolarHeat.NegativeDifferential
import PolarHeat.UniqueContinuation
import PolarHeat.ShortSegments
import PolarHeat.IntrinsicJoining

open Bundle Manifold MeasureTheory Filter Finset
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section
namespace IsolatedSymmetry

variable {X : Type} [MetricSpace X]
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E X] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

variable [IsManifold 𝓘(ℝ,E) ∞ X] [IsRiemannianManifold 𝓘(ℝ,E) X]
    [H : IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open Change Metric
variable {p : X} {e : X ≃ᵢ X} (hp : e p = p)
    (hn : ∀ v : TangentSpace 𝓘(ℝ,E) p, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p v = -v)
include hp hn

theorem local_square : ∀ᶠ z in 𝓝 p, e (e z) = z := by
  obtain ⟨V,ho,hx,h⟩ := Join.detect (E:=E) p
  have ht := e.continuous.continuousAt (x:=p)
  rw [ContinuousAt,hp] at ht
  have hu := ho.mem_nhds hx
  filter_upwards [hu,ht.eventually (eventually_mem_set.mpr hu),
    (ht.comp ht).eventually (eventually_mem_set.mpr hu)]
    with z hz he hf
  apply h.inj p hx hf hz
  have a := reversed_gradient (y:=z) hp hn (h.diff p hx _ he)
  have b := reversed_gradient (y:=e z) hp hn (h.diff p hx _ hf)
  exact (a.trans ((congrArg Neg.neg b).trans (neg_neg _))).symm

theorem involutive [CompactSpace X] : Function.Involutive e := by
  obtain ⟨r,hr,hs⟩ := short_unique (E:=E) (X:=X)
  obtain ⟨d,hd,hh⟩ := Metric.mem_nhds_iff.mp (local_square hp hn)
  have h : (e ∘ e : X → X) = id := LocalMetric.unique (segments E) (lt_min hr hd)
    (hs.shrink (min_le_left _ _)) (fun _ _ _ => by simp only [Function.comp_apply,e.dist_eq]) (fun _ _ _ => rfl)
    p (fun b hb => hh (by rw [mem_ball,dist_comm]; exact hb.trans_le (min_le_right _ _)))
  exact congrFun h

end IsolatedSymmetry

end
end PolarHeat.Riemann
