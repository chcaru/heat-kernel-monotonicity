/-
All minimizing segments in every prescribed flat, and the exact intrinsic distance test.
-/
import PolarHeat.RestrictedPresentation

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

variable {D : Submodule ℤ V}

lemma Geodesic.speed {c : ℝ → X} {v : ℝ} (h : Geodesic v c) (hγ : Segment c) :
    dist (c 0) (c 1) = v := by
  obtain ⟨r,hr,he⟩ := h 0
  obtain ⟨b,hb,hb'⟩ := exists_between (lt_min hr zero_lt_one)
  have hi := lt_min_iff.mp hb'
  have hm : b ∈ Metric.ball (0:ℝ) r := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_pos hb]
    exact hi.1
  apply mul_left_cancel₀ (abs_ne_zero.mpr (sub_ne_zero.mpr hb.ne))
  exact (hγ 0 (by simp) b ⟨hb.le,hi.2.le⟩).symm.trans
    (he _ (Metric.mem_ball_self hr) _ hm)

include s in
theorem Restricted.minimizes (x : V) :
    Segment (fun t : ℝ => q.expo (q.J.axis (t • x))) ↔ InCell Λ x := by
  obtain ⟨g,hp,hc,_⟩ := q.presentation s
  constructor
  · intro h
    have hg : Geodesic ‖x‖ (fun t : ℝ => q.expo (q.J.axis (t • x))) := by
      simpa only [map_smul,LinearIsometry.norm_map] using q.rays (q.J.axis x)
    apply (g.M.cell g.T.mem).mpr
    rw [hc,hp,Function.comp_apply]
    simpa using hg.speed h
  intro hx
  have h := g.M.segment g.T.mem hx
  rw [hc] at h
  exact h

include s in
theorem Restricted.represent {c : ℝ → X} (hc : Segment c) :
    ∃ (e : X ≃ᵢ X) (x : V), e (q.expo 0) = c 0 ∧ InCell Λ x ∧
      ‖x‖ = dist (c 0) (c 1) ∧ ∀ t ∈ Set.Icc (0:ℝ) 1, c t = e (q.expo (q.J.axis (t • x))) := by
  obtain ⟨g,hp,he,_⟩ := q.presentation s
  obtain ⟨a,ha,x,hx,hn,ht⟩ := g.M.lift_segment hc
  obtain ⟨e,rfl⟩ := g.D.conjugate _ _ ha
  have h := g.M.center _ _ ha
  rw [Function.comp_apply,g.M.center _ _ g.T.mem,hp] at h
  rw [he] at ht
  exact ⟨e,x,h,hx,hn,ht⟩

include s in
theorem Restricted.between (x y : V) :
    dist (q.expo (q.J.axis y)) (q.expo (q.J.axis x)) = ‖x-y‖ ↔ InCell Λ (x-y) := by
  obtain ⟨g,_,he,_⟩ := q.presentation s
  have h := g.M.cell (x := x-y) (g.complete y)
  rw [he] at h
  simpa using h.symm

end
end PolarHeat.Riemann
