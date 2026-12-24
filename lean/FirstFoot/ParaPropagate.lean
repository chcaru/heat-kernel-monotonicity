/-
If every nonzero spatial maximum grows, an alternating cycle survives.
-/
import FirstFoot.ParaCalc

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Parabolic

open Gaussian Wronskians ThetaRows

variable {n : ℕ} [NeZero n] {G : ℝ → ℝ → ℝ} {s T t : ℝ} {u : Fin n → ℝ}

def Grows (G : ℝ → ℝ → ℝ) (s T : ℝ) :=
  ∀ t, t ∈ Set.Icc s T → ∀ v, v ∈ Set.Icc (0:ℝ) 4 → G t v ≠ 0 →
    IsLocalMax (fun x => G t x ^ 2) v →
    ∃ a, 0 < a ∧ HasDerivAt (fun r => G r v ^ 2) a t

theorem Best.at_end (h : Best G s T t u) (hc : Joint G) (hs : 0 < s) (hh : Grows G s T) :
    t = T := by
  refine h.time.2.eq_or_lt.resolve_right fun ht => ?_
  have hr : ∀ᶠ a in 𝓝[>] t, ∀ i ∈ (univ : Finset (Fin n)), G t (u i)^2 < G a (u i)^2 := by
    rw [Finset.eventually_all]
    intro i _
    obtain ⟨a,ha,hd⟩ := hh t h.time (u i) ⟨h.inside.1 i,h.inside.2 i⟩
      (h.frame.nonzero i) (h.local_max hc hs i)
    exact rise hd ha
  have hf : ∀ᶠ a in 𝓝[>] t, Frame (G a) u :=
    hc.stable (hs.trans_le h.time.1) h.frame (tendsto_id.mono_left nhdsWithin_le_nhds)
      tendsto_const_nhds
  obtain ⟨a,⟨ha,hg⟩,he⟩ := ((hr.and hf).and
    (show ∀ᶠ a in 𝓝[>] t, a ∈ Set.Ioo t T from Ioo_mem_nhdsGT ht)).exists
  exact (h.maximum a ⟨h.time.1.trans he.1.le,he.2.le⟩ u hg).not_gt
    (prod_lt_prod_of_nonempty (fun i _ => sq_pos_of_ne_zero (h.frame.nonzero i)) ha
      univ_nonempty)

theorem propagate (hc : Joint G) (hp : ∀ t, 0 < t → Paired (G t))
    (hs : 0 < s) (ht : s ≤ T) (hh : Grows G s T) (hf : ∃ u : Fin n → ℝ, Frame (G s) u) :
    ∃ w : Fin n → ℝ, Frame (G T) w := by
  obtain ⟨u,hu⟩ := hf
  obtain ⟨t,w,hw⟩ := best hc hp hs ht hu
  rw [← hw.at_end hc hs hh]
  exact ⟨w,hw.frame⟩

end Parabolic

end
end HeatKernel.FirstFoot
