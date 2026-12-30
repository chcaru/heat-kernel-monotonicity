/-
Off-cut value, first and mixed second derivative limits in new flat coordinates.
-/
import PolarHeat.MatchedAmplitude
import PolarHeat.PullSource
import PolarHeat.OffCut

open Filter Real Finset
open scoped Topology RealInnerProductSpace

namespace PolarHeat
noncomputable section

open PDE
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {A : V ≃ₗᵢ[ℝ] W} {Λ : Submodule ℤ V} {L : Submodule ℤ W}
    {X : Type} [MetricSpace X]

variable {ι κ : Type} [Fintype ι] [Fintype κ] {Q : ι → Factor V} {P : κ → Factor W}
open Deck

open JacobiFrame
attribute [local instance] JacobiFrame.normed JacobiFrame.inner JacobiFrame.finite
variable {M : LocalFlats X L} {T : Transvection M}
    {J : JacobiFrame Q} (c : ∀ v, v ∈ Λ ↔ A v ∈ L) (r : RootMatch Q P A)

variable {G : ℝ → W → ℝ}
    {S : ℝ → ℝ} {z x : V}

lemma unweight_pull (t : ℝ) (f : W → ℝ) (x z : V) :
    unweight t z x (f ∘ A) = unweight t (A z) (A x) f ∘ A := by
  funext y
  simp [unweight,← map_sub]

lemma unweight_smooth {f : W → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ) (a b : W) :
    ContDiff ℝ 2 (unweight t a b f) := by
  unfold unweight
  exact (((((contDiff_id.sub contDiff_const).norm_sq ℝ).sub contDiff_const).div_const _).exp).mul hf

include r in
theorem OffCut.pull (u : OffCut P S G (A z) (A x)) :
    OffCut Q S (fun t => G t ∘ A) z x where
  smooth t ht := (u.smooth t ht).comp A.contDiff
  value := by
    have hv := u.value
    rw [← map_sub,r.amplitude] at hv
    exact hv
  slope v := by
    have hv := u.slope (A v)
    rw [← map_sub,r.amplitude,r.slope] at hv
    refine hv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [unweight_pull,pull_gradient A ((unweight_smooth (u.smooth t ht) _ _ _).differentiable (by decide))]
  second_order v w := by
    obtain ⟨a,ha⟩ := u.second_order (A v) (A w)
    refine ⟨a,ha.congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [unweight_pull,pull_hessian A (unweight_smooth (u.smooth t ht) _ _ _)]
end
end PolarHeat
