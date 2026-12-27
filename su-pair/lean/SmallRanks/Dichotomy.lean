/-
At every positive time and at each pole, geodesic monotonicity on
SU(n) holds exactly in degrees at most three. In these degrees the
order is strict on every nonconstant minimizing segment.
-/
import SmallRanks.Segment

open Finset Filter Real
open scoped Topology Matrix.Norms.L2Operator ContDiff ComplexConjugate

namespace HeatKernel.FirstFoot.SmallRanks
noncomputable section

open Turns Weyl MatrixHeat

open MetricHeat

variable {n d : ℕ} {B : Fin d → Mat n} {t : ℝ}

def StrictlyDecreasing (h : Axes B) (a : SU n) (f : SU n → ℝ) : Prop :=
  ∀ R : ℝ, 0 < R → ∀ γ : ℝ → SU n, γ 0 = a → UnitInterval h R γ →
    StrictAntiOn (fun s => f (γ s)) (Set.Icc 0 R)

theorem strict_implies {h : Axes B} {a : SU n} {f : SU n → ℝ} (hs : StrictlyDecreasing h a f) :
    Decreasing h a f := fun R hR γ h0 hg => (hs R hR γ h0 hg.2).antitoneOn

theorem degree (hn : 2 ≤ n) (ht : 0 < t) (h : Axes B) (a : SU n) :
    (Decreasing h a (heat t a) ↔ n ≤ 3) ∧
      (StrictlyDecreasing h a (heat t a) ↔ n ≤ 3) := by
  have he : Decreasing h a (heat t a) → n ≤ 3 := by
    intro hm
    by_contra! hl
    exact (MetricHeat.rise hl h ht).failure a hm
  exact ⟨⟨he,fun hs => decreasing hn hs ht h a⟩,
    ⟨fun hs => he (strict_implies hs),fun hs _ hR _ h0 hg => strict hn hs ht h a hR h0 hg⟩⟩

theorem any_kernel (hn : 2 ≤ n) (ht : 0 < t) (h : Axes B) (a : SU n)
    {K : ℝ → SU n → ℝ} (hk : Kernel (by omega : 0 < n) h a K) :
    (Decreasing h a (K t) ↔ n ≤ 3) ∧
      (StrictlyDecreasing h a (K t) ↔ n ≤ 3) := by
  rw [hk.unique ht]
  exact degree hn ht h a

theorem main (hn : 2 ≤ n) (ht : 0 < t) :
    ∃ (B : Fin (n^2-1) → Mat n) (h : Axes B),
      let hp : 0 < n := by omega
      (∀ a, Kernel hp h a (fun s => heat s a) ∧
        ∀ K, Kernel hp h a K → ∀ s, 0 < s → K s = heat s a) ∧
      (∀ a, (Decreasing h a (heat t a) ↔ n ≤ 3) ∧
        (StrictlyDecreasing h a (heat t a) ↔ n ≤ 3)) ∧
      (4 ≤ n → Rising h (heat t)) := by
  have hp : 0 < n := by omega
  obtain ⟨B,h⟩ := coordinates_exist hp
  exact ⟨B,h,fun a => ⟨intrinsic_heat hp h a,fun _ hk _ hs => hk.unique hs⟩,
    degree hn ht h,fun hl => MetricHeat.rise hl h ht⟩

end
end HeatKernel.FirstFoot.SmallRanks
