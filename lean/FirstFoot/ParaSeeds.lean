/-
Only arbitrarily small times are needed to initiate the degree induction.
-/
import FirstFoot.ParaInduct

open Finset Real Filter
open scoped Topology

namespace HeatKernel.FirstFoot
noncomputable section

namespace Parabolic

open Gaussian Wronskians ThetaRows

variable {m r : ℕ} {y : ℝ}

def Early (m r : ℕ) (y : ℝ) :=
  ∀ᶠ t in 𝓝[>] (0:ℝ), Alternates (m+r) t ((bank m (m+r) y r).eval t)

theorem Early.start (hh : Early m r y) : Start m r y := by
  intro T ht
  obtain ⟨s,hs,he⟩ := ((show ∀ᶠ s in 𝓝[>] (0:ℝ), s ∈ Set.Ioo 0 T
    from Ioo_mem_nhdsGT ht).and hh).exists
  exact ⟨s,hs.1,hs.2.le,he⟩

theorem common_good (hm : 0 < m)
    (h : ∀ d, 0 < d → d ≤ m → Start d 0 y) : Good m 0 y := by
  induction m with
  | zero => omega
  | succ m ih =>
    apply extend_zero _ (h _ (by omega) le_rfl)
    by_cases hh : m = 0
    · subst m
      exact empty_clear _
    exact (ih (by omega) (fun d hd he => h d hd (by omega))).ordinary (by omega)

def Seeds (m : ℕ) :=
  (∀ d, 0 < d → d ≤ m → Start d 0 (foot (m+1))) ∧
    Start m 1 (foot (m+1)) ∧ Start m 2 (foot (m+1))

theorem Seeds.three (h : Seeds m) (hm : 0 < m) : Three m := by
  have ha := common_good hm h.1
  have hb := extend_turn ha hm h.2.1
  have hc := extend_turn hb (by omega) h.2.2
  intro r hr
  interval_cases r
  · exact ha
  · exact hb
  exact hc

end Parabolic

end
end HeatKernel.FirstFoot
