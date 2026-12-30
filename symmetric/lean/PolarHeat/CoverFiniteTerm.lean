/-
Transfer the finite Hessian term to the base manifold via a suitable polar cover.
-/
import PolarHeat.BisectorDistance
import PolarHeat.BisectorRescale
import PolarHeat.ManifoldBranchRate
import PolarHeat.IntrinsicUpstairs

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

variable [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {K : ℝ → X → X → ℝ}
    (k : HeatKernel E μ K)
include s k

open Deck
variable {z v : V}
include q

open Real Geometry Module

open Bridge
variable {τ : Type} [Fintype τ] {W : τ → V} {S : Submodule ℤ V}
    (h : ∀ y, Nearest Λ (mid z) y ↔ y = 0 ∨ y = z)
    (hn : z ∉ S) (tr : Transversal Λ S W) (hz : CentralValues Q z)
include h hn tr hz

set_option maxHeartbeats 850000 in
theorem Restricted.cover_rate (lo : corootSpan Q ≤ S) (hv : ⟪v,z⟫ = 0) :
    let G := fun t (w : V) => K t (q.expo 0) (q.expo (q.J.axis w))
    ∃ r : ℝ, Tendsto (fun t => second (G t) (mid z) v z / G t (mid z) +
      ‖z‖^2/(4*t) * ⟪curvature Q z,v⟫) (𝓝[>] (0:ℝ)) (𝓝 r) := by
  haveI := s.compact
  obtain ⟨g,ha,he,_,_,_⟩ := q.presentation s
  haveI := g.discrete
  haveI := discrete_subgroup tr.sub
  obtain ⟨Y,_,_,_,p,sy,c,U,⟨d⟩⟩ := q.period_cover s lo tr
  haveI := sy.compact
  obtain ⟨r,hr⟩ := q.lift_presentation c d
  obtain ⟨b,hp,hb,-,-,ht⟩ := r.presentation sy
  have hc := c.metric.polar d he (hb.trans hr) b.complete
  letI := borel Y
  haveI : BorelSpace Y := ⟨rfl⟩
  obtain ⟨μ',K',k'⟩ := sy.kernel.1
  haveI := (ht k').probability
  obtain ⟨ds⟩ := (ht k').spectral
  let J := fun t w => K' t (r.expo 0) (r.expo (r.J.axis w))
  have eJ : J = onFlat b.T K' := by funext t w; rw [onFlat,hp,hb]; rfl
  have hr0 := Bisector.one h tr.sub hn ((h 0).mpr (Or.inl rfl))
  rw [sub_zero] at hr0
  have rate := (r.branch_rate sy k' hr0.1 hr0.2 hz).2.2 v hv
  have hs := r.flat_facts sy k'
  let B := ‖z‖^2/4 * ⟪curvature Q z,v⟫
  have eq (t:ℝ) : ‖z‖^2/(4*t) * ⟪curvature Q z,v⟫ = B/t := by unfold B; ring
  simp only [eq] at rate ⊢
  have hJ : SheetExpansion S Q (diagWeight K' b.T.pole) (Bisector.shift J) := by
    rw [eJ]
    exact (ht k').sheets
  have hd : Bisector.Distant S (diagWeight K' b.T.pole) J := by
    rw [eJ]
    exact Bisector.distant (ht k').midpoint (ht k').sheets.size
  have hx := Bisector.retain (J:=J) (v:=v) (B:=B) h hn hJ tr hd
    (fun t hv => ⟨(hs _ hv).1,(hs _ hv).2.1⟩) rate
  haveI : Nonempty τ := (tr.complete 0 Λ.zero_mem).nonempty
  have hm : 0 < (Fintype.card τ:ℝ) := by positivity
  refine ⟨_, Bisector.rescale hm ?_ (fun _ hp => (q.flat_facts s k _ hp).1) hx⟩
  intro t h₀
  rw [eJ]
  have form := hc.formula tr ds (s.canonical k) h₀
  unfold onFlat at form
  rw [ha,he] at form
  exact form
end
end PolarHeat.Riemann
