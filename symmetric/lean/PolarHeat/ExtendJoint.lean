/-
Iterate the derivative law for half-times from arbitrarily short pairs.
-/
import PolarHeat.MidpointSupport
import PolarHeat.MovingLog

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
    {μ : Measure X} [IsProbabilityMeasure μ] [CompactSpace X]

namespace Bridge

variable {σ : ℝ → ℝ} {c : ℝ → X}

/-- Propagate the joint derivative limit from a neighborhood of the
diagonal to the halves of arbitrary shortest segments. -/
theorem extend_joint (S : Symmetries X) (j : Joined X)
    (hk : Bridge.Semigroup μ K c) (hu : Upper K c)
    (hs : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < σ t ∧ |σ t| ≤ 1) (hl : Lower K σ)
    (hr : 0 < r) (h : ∀ b, dist b (c 0) < r → JointLaw K c b) (a : X) :
    HalfDerivative K a c := by
  have aux (n : ℕ) : ∀ a b, b ∈ midpoints a (c 0) →
      dist b (c 0) < 2^n*r → JointLaw K c b := by
    induction n with
    | zero =>
      intro a b _ hb
      exact h _ (by simpa using hb)
    | succ n ih =>
      intro a b hb hdist
      have h' (z m) (hm : m ∈ midpoints z (c 0)) (hz : dist z (c 0) = dist b (c 0)) :
          JointLaw K c m := by
        refine ih _ _ hm ?_
        rw [hm.2,hz]
        rw [pow_succ] at hdist
        linarith
      obtain ⟨d,hd⟩ := middle_deriv S j hb fun z m hm hz => by
        obtain ⟨e,he,-⟩ := h' z m hm hz
        exact ⟨e,he⟩
      exact moving_log hk hu hs hl (half_of_joint fun m hm => h' b m hm rfl) hd
  refine half_of_joint fun b hb => ?_
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (dist b (c 0)/r) (show (1:ℝ) < 2 by norm_num)
  exact aux n a b hb ((div_lt_iff₀ hr).mp hn)

end Bridge
end
end PolarHeat
