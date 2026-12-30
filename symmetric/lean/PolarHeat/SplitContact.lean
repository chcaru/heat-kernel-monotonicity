/-
The touching squared-distance support fixes the derivative at every minimum. Compactness gives uniform slack.
-/
import PolarHeat.SplitEnergy
import PolarHeat.CompactGradientPhase

open Filter Metric
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section
open Real
namespace Gradient

variable {X : Type} [MetricSpace X] {a x y z : X} {c : ℝ → X}
    {r s B A R C ε t : ℝ} {L : X → ℝ}

lemma contact (hr : 0 < r) (hs : 0 < s) (e : r+s = 1)
    (h : cost r s a (c 0) z = dist a (c 0)^2)
    (hb : HasDerivAt (fun u => dist a (c u)^2/2) B 0)
    (hl : HasDerivAt (fun u => dist z (c u)^2/2) A 0) :
    A/s = B := by
  have hd := (((hl.div_const s).const_add (dist a z ^ 2 / (2*r))).sub hb)
  have hm : IsLocalMin (fun u => dist a z ^ 2 / (2*r) +
      dist z (c u) ^ 2 / 2 / s - dist a (c u)^2/2) 0 := by
    apply Eventually.of_forall
    intro t
    have h₁ := lower hr hs e a (c t) z
    unfold cost at h h₁
    change dist a z ^ 2 / (2*r) + dist z (c 0) ^ 2 / 2 / s - dist a (c 0)^2/2 ≤ _
    simp only [div_right_comm _ (2:ℝ) s]
    linarith
  exact sub_eq_zero.mp (hm.hasDerivAt_eq_zero hd)

lemma slack [CompactSpace X] {f : X → ℝ} {P : X → Prop} (hc : Continuous f)
    (h : ∀ y, A ≤ f y) (hp : ∀ y, f y = A → ∀ᶠ z in 𝓝 y, P z) :
    ∃ b > A, ∀ y, f y < b → P y := by
  let U := {y | ∀ᶠ z in 𝓝 y, P z}
  have hu : IsOpen U := isOpen_setOf_eventually_nhds
  rcases Set.eq_empty_or_nonempty Uᶜ with he | he
  · refine ⟨A+1,lt_add_one _,fun y _ => ?_⟩
    have hi : y ∈ U := by
      by_contra hn
      have h' : y ∈ Uᶜ := hn
      rw [he] at h'
      exact h'
    exact Eventually.self_of_nhds hi
  obtain ⟨u,hu',hm⟩ := hu.isClosed_compl.isCompact.exists_isMinOn he hc.continuousOn
  refine ⟨f u,(h u).lt_of_ne (fun h => hu' (hp u h.symm)),fun y hy => ?_⟩
  have hi : y ∈ U := by
    by_contra hn
    exact (hm (show y ∈ Uᶜ from hn)).not_gt hy
  exact Eventually.self_of_nhds hi
end Gradient
end
end PolarHeat.Riemann
