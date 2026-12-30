/-
Uniqueness of the shortest lift persists near each regular endpoint.
-/
import PolarHeat.RegularWindow

open Bundle Manifold MeasureTheory Filter
open scoped Manifold ContDiff Topology RealInnerProductSpace

namespace PolarHeat.Riemann
noncomputable section

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {X : Type} [MetricSpace X] [ChartedSpace E X]

variable {T : Type} [NormedAddCommGroup T] [InnerProductSpace ℝ T]
    [FiniteDimensional ℝ T] [IsManifold 𝓘(ℝ,E) ∞ X]
    [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    {φ : T → X} {a : T} {x : X}

open Geometry Metric

def Sole (φ : T → X) (a : T) : Prop :=
  ∀ b, φ b = φ a → ‖b‖ ≤ ‖a‖ → b = a

omit [MetricSpace X] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] in
lemma Sole.one {b : T} (ha : Sole φ a) (hb : Sole φ b) (he : φ a = φ b) :
    a = b := by
  rcases le_total ‖a‖ ‖b‖ with h|h
  · exact hb _ he h
  exact (ha _ he.symm h).symm

omit [MetricSpace X] [InnerProductSpace ℝ T] [FiniteDimensional ℝ T] in
lemma Sole.zero (φ : T → X) : Sole φ 0 := by
  intro b _ hb
  simpa using hb

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : X => TangentSpace 𝓘(ℝ,E) x)]
    [IsContMDiffRiemannianBundle 𝓘(ℝ,E) ∞ E (fun x : X => TangentSpace 𝓘(ℝ,E) x)] in
theorem Sole.near (ha : Sole φ a) (s : ContMDiff 𝓘(ℝ,T) 𝓘(ℝ,E) ∞ φ)
    (hr : Parameters.Regular E φ a) : ∀ᶠ y in 𝓝 a, Sole φ y := by
  obtain ⟨ψ,hψ⟩ := hr.local_inverse s
  obtain ⟨U,hu,ho,hm⟩ := _root_.mem_nhds_iff.mp hψ.left
  let A := {z : T × T | z.2 ∈ U ∨ φ z.2 ≠ φ z.1 ∨ ‖z.1‖ < ‖z.2‖}
  have hA : IsOpen A :=
    (ho.preimage continuous_snd).union ((isOpen_ne_fun
      (s.continuous.comp continuous_snd) (s.continuous.comp continuous_fst)).union
        (isOpen_lt continuous_fst.norm continuous_snd.norm))
  obtain ⟨W,V,hw,_,ha',hv,hp⟩ := generalized_tube_lemma (isCompact_singleton (x := a))
    (isCompact_closedBall (0:T) (‖a‖+1)) hA (by
      rintro ⟨x,y⟩ ⟨hx,_⟩
      obtain rfl : x = a := hx
      change y ∈ U ∨ φ y ≠ φ x ∨ ‖x‖ < ‖y‖
      by_cases he : φ y = φ x
      · rcases lt_or_ge ‖x‖ ‖y‖ with h|h
        · exact .inr (.inr h)
        exact .inl ((ha _ he h).symm ▸ hm)
      exact .inr (.inl he))
  filter_upwards [hw.mem_nhds (ha' rfl),ho.mem_nhds hm,
    continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one ‖a‖))] with x hx hx' hb
  intro y he hy
  have hV := hv (mem_closedBall.mpr (by rw [dist_zero_right];exact hy.trans (le_of_lt hb)))
  have hU := hp (show (x,y) ∈ W ×ˢ V from ⟨hx,hV⟩)
  have h₁ := hu (hU.resolve_right (not_or.mpr ⟨not_not.mpr he,not_lt.mpr hy⟩))
  have h₂ := hu hx'
  change ψ (chartAt E (φ a) (φ y)) = y at h₁
  rw [he] at h₁
  exact h₁.symm.trans h₂
end
end PolarHeat.Riemann
