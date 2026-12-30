/-
Choose the last time step inside a normal window and control every near-minimizer uniformly.
-/
import PolarHeat.SplitContact

open Filter Metric
open scoped Topology

namespace PolarHeat.Riemann
noncomputable section
open Real
namespace Gradient

variable {X : Type} [MetricSpace X] {a x y z : X} {c : ℝ → X}
    {r s B A R C ε t : ℝ} {L : X → ℝ}

lemma choose_length (hR : 0 < R) (hA : 0 < A) (a x : X) :
    ∃ s : ℝ, 0 < s ∧ s < 1 ∧ s * dist a x < A ∧ dist a x^2 < R/s := by
  have h₁ : ∀ᶠ t : ℝ in 𝓝 0, t * dist a x < A :=
    (continuousAt_id.mul continuousAt_const).eventually
      (gt_mem_nhds (by simpa using hA : (0:ℝ)*dist a x < A))
  have h₂ : ∀ᶠ t : ℝ in 𝓝 0, dist a x ^ 2 * t < R :=
    (continuousAt_const.mul continuousAt_id).eventually
      (gt_mem_nhds (by simpa using hR : dist a x ^ 2*(0:ℝ) < R))
  obtain ⟨s,hs,ha,hr⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT one_pos)).and
    ((h₁.and h₂).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨s,hs.1,hs.2,ha,(lt_div_iff₀ hs.1).mpr hr⟩

lemma near [CompactSpace X] (hr : 0 < r) (hs : 0 < s) (e : r+s = 1)
    (hb : HasDerivAt (fun u => dist a (c u)^2/2) B 0)
    (hl : ∀ y ∈ ball (c 0) A, ContinuousAt L y ∧
      HasDerivAt (fun u => dist y (c u)^2/2) (2*L y) 0)
    (hA : s * dist a (c 0) < A) (hε : 0 < ε) :
    ∃ g > dist a (c 0)^2, ∀ y, cost r s a (c 0) y < g → |B - 2*L y/s| ≤ ε := by
  apply slack (f := cost r s a (c 0)) (by unfold cost;fun_prop)
    (lower hr hs e _ _)
  intro y hy
  obtain ⟨hc,hd⟩ := hl y (by rw [mem_ball,endpoint hr hs e hy];exact hA)
  have ht : ContinuousAt (fun z => |B - 2*L z/s|) y :=
    (continuousAt_const.sub ((continuousAt_const.mul hc).div_const _)).abs
  have he : |B - 2*L y/s| < ε := by
    rwa [contact hr hs e hy hb hd,sub_self,abs_zero]
  exact ht.eventually (ge_mem_nhds he)
end Gradient
end
end PolarHeat.Riemann
