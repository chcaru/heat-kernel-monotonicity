/-
A multiplier tending to zero on the diagonal produces a small error uniformly in the testing variable.
-/
import PolarHeat.ProbeLimits
import PolarHeat.ProbeDecay

open MeasureTheory Filter Real Metric
open scoped Topology

namespace PolarHeat.Riemann.Diffusion
noncomputable section

variable {X : Type} [MetricSpace X] {d t : ℝ} {x y : X}

variable [CompactSpace X] {l : StrongDual ℝ C(X,ℝ)} {f g : C(X,ℝ)}

variable {J : Type*} {q : Filter J} {ε : J → ℝ} {u v : J → X} {p : J → C(X,ℝ)}

theorem relative (d : ℝ) (he : Tendsto ε q (𝓝[>] 0)) (hu : Tendsto u q (𝓝 x))
    {k : J → X → ℝ} {K : X → ℝ}
    (hk : ∀ y, Tendsto (fun z : J × X => k z.1 z.2) (q ×ˢ 𝓝 y) (𝓝 (K y)))
    (hz : K x = 0) (hp : ∀ᶠ j in q, ∀ y, p j y - probe d (ε j) (u j) y =
      probe d (ε j) (u j) y * k j y) :
    Relative p (fun j => probe d (ε j) (u j)) q := by
  intro δ hd
  apply all_points
  intro y
  have ht := he.eventually self_mem_nhdsWithin
  have H : ∀ᶠ z : J × X in q ×ˢ 𝓝 y, 0 < ε z.1 ∧
      p z.1 z.2 - probe d (ε z.1) (u z.1) z.2 = probe d (ε z.1) (u z.1) z.2 * k z.1 z.2 :=
    (tendsto_fst.eventually (ht.and hp)).mono fun z h => ⟨h.1,h.2 _⟩
  by_cases hy : y = x
  · have hc := (hk y).abs
    rw [hy,hz,abs_zero] at hc
    subst y
    filter_upwards [H,hc.eventually (gt_mem_nhds hd)] with z h h'
    rw [h.2,abs_mul,abs_of_pos (probe_pos h.1 _ _ _)]
    nlinarith [probe_pos h.1 d (u z.1) z.2]
  have hc := ((away d (he.comp tendsto_fst) (hu.comp tendsto_fst) (v:=Prod.snd) tendsto_snd
    hy).mul (hk y)).abs
  rw [zero_mul,abs_zero] at hc
  filter_upwards [H,hc.eventually (gt_mem_nhds hd)] with z h h'
  rw [h.2]
  exact h'.le.trans (le_mul_of_one_le_right hd.le (le_add_of_nonneg_left
    (probe_pos h.1 d (u z.1) z.2).le))

end
end PolarHeat.Riemann.Diffusion
