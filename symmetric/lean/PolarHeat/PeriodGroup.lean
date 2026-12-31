/-
Identify the quotient of periods with the fundamental group, on each geodesic generator.
-/
import PolarHeat.GeodesicMonodromy
import PolarHeat.CoveringPaths

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Type} [MetricSpace X] [ChartedSpace E X]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]

open PDE
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {ι : Type} [Fintype ι] {Q : ι → Factor V} {Λ : Submodule ℤ V}
    (q : Restricted E X Q Λ) (s : Symmetric E X)

open Deck

include s in
theorem Restricted.group_of_lifts {Y : Type} [TopologicalSpace Y] [SimplyConnectedSpace Y]
    {p : Y → X} {r : X → X} (d : FlatLift p (q.expo ∘ q.J.axis) r (corootSpan Q)) :
    ∃ e : (Λ ⧸ (corootSpan Q).comap Λ.subtype) ≃+ Additive (FundamentalGroup X (q.expo 0)),
      ∀ v : Λ, (e (((corootSpan Q).comap Λ.subtype).mkQ v)).toMul =
        FundamentalGroup.fromPath (.mk (q.periodPath v)) := by
  let K := (corootSpan Q).comap Λ.subtype
  obtain ⟨f,hf⟩ := q.fiber_of_lifts d
  let a : p ⁻¹' {q.expo 0} := f (K.mkQ 0)
  let b : FundamentalGroup X (q.expo 0) ≃ (p ⁻¹' {q.expo 0}) :=
    Equiv.ofBijective _ (path_sheets d.covering (z := q.expo 0) a)
  let g := (f.trans b.symm).trans Additive.ofMul
  have ha (v w : Λ) : d.covering.monodromy (.mk (q.periodPath w)) (f (K.mkQ v)) =
      f (K.mkQ (v+w)) := q.period_action s d v w _ _ (hf _) (hf _)
  have he (v : Λ) : (g (K.mkQ v)).toMul = FundamentalGroup.fromPath (.mk (q.periodPath v)) := by
    change b.symm (f (K.mkQ v)) = _
    apply b.symm_apply_eq.mpr
    exact (show d.covering.monodromy (.mk (q.periodPath v)) a = f (K.mkQ v) by
      simpa only [zero_add] using ha 0 v).symm
  suffices ∀ x y, g (x+y) = g x + g y from ⟨⟨g,this⟩,he⟩
  intro x y
  obtain ⟨v,rfl⟩ := K.mkQ_surjective x
  obtain ⟨w,rfl⟩ := K.mkQ_surjective y
  rw [← map_add]
  apply Additive.toMul.injective
  change (g (K.mkQ (v+w))).toMul = (g (K.mkQ v)).toMul * (g (K.mkQ w)).toMul
  rw [he,he,he,FundamentalGroup.mul_def]
  apply b.injective
  change d.covering.monodromy (.mk (q.periodPath (v+w))) (f (K.mkQ 0)) =
    d.covering.monodromy (.trans (.mk (q.periodPath w)) (.mk (q.periodPath v))) (f (K.mkQ 0))
  rw [d.covering.monodromy_trans_apply,ha,ha,ha,zero_add,zero_add,add_comm v w]

end
end PolarHeat.Riemann
