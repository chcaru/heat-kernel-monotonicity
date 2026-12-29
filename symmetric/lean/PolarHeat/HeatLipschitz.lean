/-
A global Lipschitz bound at each fixed positive time from the mixed spectral series.
-/
import PolarHeat.SourceBridge

open Finset Real Filter
open scoped Topology

namespace PolarHeat
noncomputable section

open scoped RealInnerProductSpace
open PDE MeasureTheory Metric Module Bridge

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type} [Fintype ι] {R : ι → Factor V}
    {X : Type} [MetricSpace X] {L : Submodule ℤ V}
    {M : LocalFlats X L} {T : Transvection M}
    {a b x y : X} {r t s h : ℝ}


variable {K : ℝ → X → X → ℝ} [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] [CompactSpace X] [FiniteDimensional ℝ V]

attribute [local instance] LaplaceData.normed LaplaceData.hilbert LaplaceData.finite
attribute [local instance] SpectralSpace.normed SpectralSpace.hilbert SpectralSpace.finite

/- A lifted shortest segment with a prescribed first endpoint. -/
omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] [FiniteDimensional ℝ V] in
theorem RadialMetric.based (d : RadialMetric R T) (x y : X) :
    ∃ (e : X ≃ᵢ X) (v : V), e T.pole = x ∧ e (T.chart v) = y ∧
      InCell L v ∧ ‖v‖ = dist x y := by
  obtain ⟨g,h,rfl,rfl⟩ := M.joining x y
  obtain ⟨f,hf,v,hv,hn,he⟩ := M.lift_segment h
  obtain ⟨e,rfl⟩ := d.conjugate _ _ hf
  have h0 := M.center _ _ hf
  have h1 := he 1 ⟨zero_le_one,le_rfl⟩
  rw [one_smul,Function.comp_apply] at h1
  rw [Function.comp_apply,M.center _ _ T.mem] at h0
  exact ⟨e,v,h0,h1.symm,hv,hn⟩

theorem LaplaceData.lipschitz (p : LaplaceData μ K) (d : RadialMetric R T) (ht : 0 < t) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a x y, |K t a x - K t a y| ≤ C * dist x y := by
  let P := p.spectrum d
  have hm : p.resolution.Motion T.pole T.chart := by
    have h := P.geometry.motion P.symmetry P.pole
    have e : (fun y => P.translation.move y P.pole) = T.chart := funext d.at_pole
    rw [e] at h
    exact h
  obtain ⟨J,S,h⟩ := p.resolution.sources hm
  have hi := (p.canonical T.S M.joining).invariant
  have hp := p.kernel.pos _ (half_pos ht) T.pole T.pole
  refine ⟨(1+2/t)*(K (t/2) T.pole T.pole + K (t/2) T.pole T.pole),by positivity,?_⟩
  intro a x y
  obtain ⟨e,v,rfl,rfl,-,hn⟩ := d.based x y
  obtain ⟨z,rfl⟩ := e.surjective a
  obtain ⟨e',_,hz,-⟩ := d.based z z
  have hk : K (t/2) z z = K (t/2) T.pole T.pole := by
    simpa only [hz] using hi e' _ (half_pos ht) T.pole T.pole
  rw [hi _ _ ht,hi _ _ ht,← hn,abs_sub_comm]
  let f := fun s : ℝ => (S z).profile t (0 + s • v)
  have hd (s : ℝ) := (S z).along v t ht 0 s
  have h' := (h _ (half_pos ht) z).2
  rw [hk] at h'
  have hb (s) (_ : s ∈ Set.univ) : ‖deriv f s‖ ≤
      ((1+2/t)*‖v‖)*(K (t/2) T.pole T.pole + K (t/2) T.pole T.pole) := by
    rw [Real.norm_eq_abs,show deriv f s = _ from (hd s).deriv]
    exact (((S z).step (0,v)).below_trace ht _).trans (((S z).envelope_step ht v).trans
      (mul_le_mul_of_nonneg_left h' (by positivity)))
  have hu := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
    (f := f) (fun s _ => (hd s).differentiableAt) hb (Set.mem_univ 0) (Set.mem_univ 1)
  simp only [f,zero_smul,zero_add,one_smul,(h _ ht z).1,M.center _ _ T.mem,
    Real.norm_eq_abs,sub_zero,abs_one,mul_one] at hu
  exact hu.trans_eq (by ring)

end
end PolarHeat
