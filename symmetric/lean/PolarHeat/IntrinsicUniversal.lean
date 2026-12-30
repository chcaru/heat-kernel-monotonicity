/-
The universal product decomposition, deck group and coset costs at every pole of a compact symmetric manifold.
-/
import PolarHeat.UniversalDistance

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

attribute [local instance] CompactModel.metric MarkedProduct.metric UniversalLeaf.metric
open CompactModel

include s

set_option maxHeartbeats 700000 in
theorem Symmetric.universal_at (x : X) :
    ∃ (W : Type) (_ : NormedAddCommGroup W) (_ : InnerProductSpace ℝ W)
      (_ : FiniteDimensional ℝ W) (J : Type) (_ : Fintype J)
      (P : J → Factor W) (L : Submodule ℤ W) (m : CompactModel X P L),
      m.map (m.chart 0) = x ∧ LocalCover m.map ∧ SimplyConnectedSpace m.Space ∧
      PolarHeat.Joined m.Space ∧
      (∃ (_ : DiscreteTopology (periodsIn L (curved P)ᗮ)),
        IsZLattice ℝ (periodsIn L (curved P)ᗮ)) ∧
      (let u := m.leaf (flatIndex P L)
       Isometry u.axis ∧ Function.Surjective u.axis) ∧
      (∀ i : Index P L, i ≠ flatIndex P L →
        let u := m.leaf i
        CompactSpace u.N ∧ SimplyConnectedSpace u.N ∧ Irreducible u.N ∧
          Marked u.N (rootsIn P i.val) (corootSpan (rootsIn P i.val)) u.axis ∧
          Finite (CentralAction.centerGroup u.symmetry)) ∧
      (∀ a b : m.Space, dist a b ^ 2 = ∑ i, dist (a i) (b i) ^ 2) ∧
      (∀ a b : m.Space, m.map b = m.map a ↔ ∃ z ∈ L, m.move z a = b) ∧
      (∃ e : (L ⧸ (corootSpan P).comap L.subtype) ≃+ Additive m.deckGroup,
       ∀ z : L, ∀ a, (e (((corootSpan P).comap L.subtype).mkQ z)).toMul.val a = m.move z a) ∧
      (∀ v, ∀ z ∈ L, IsLeast ((fun w => ‖v-w‖) '' {w | w-z ∈ corootSpan P})
        (dist (m.chart v) (m.move z (m.chart 0)))) := by
  obtain ⟨V',_,_,_,ι',_,P,L,q,hx,_⟩ := s.factors_at x
  obtain ⟨W,_,_,_,J,_,R,H,a,m,_,_,he⟩ := q.compact_product s
  refine ⟨W,inferInstance,inferInstance,inferInstance,J,inferInstance,R,H,m,
    ?_,m.covering.localCover,m.simply_connected,m.covering.upstairs,m.pure_lattice,
    m.euclidean,?_,MetricProduct.square,m.orbits,m.quotient,fun v _ hz => m.coset v hz⟩
  · rw [CompactModel.map,Function.comp_apply,m.chart_project]
    have h := he 0
    rw [map_zero,map_zero] at h
    exact h.symm.trans hx
  intro i hi
  obtain ⟨-,hc,hr,hs,hm,hf⟩ := m.curved_leaf hi
  exact ⟨hc,hs,hr,hm,hf⟩
end
end PolarHeat.Riemann
